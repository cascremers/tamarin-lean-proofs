import External.tls13_draft10.proof_partial_mutual_secrets.CachedConfig

namespace TLS_13_secrets.kc_origin
open Tamarin.Semantics GroundExecution ServerCredentials CachedConfig
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private def arg (t : TheoryTerm) (i : Nat) : TheoryTerm :=
  match t with | .app _ xs => xs[i]?.getD (.pub "") | _ => .pub ""

theorem proof : TLS_13_secrets.kc_origin := by
  rintro tr adm θ θs actor _ peer _ y _ config _ a _ b _ ga _ z _ t ⟨commit,challenge⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "CommitKC" [cls actor,cls peer,cls (lit "client"),cls (pair y config)]) commit
  change ep ∈ [(R[30],R[30].actions[4])] at he
  obtain rfl := List.mem_singleton.mp he
  have server : cls (pub σ "S") = cls peer := Option.some.inj (col same 1)
  have both := (fire.firingAt valid).actionsAt (f := row "DHChal" [cls a,cls b,cls ga,cls y,cls z]) challenge
  obtain ⟨p,hp,equal⟩ := List.mem_map.mp both
  have named : p ∈ R[30].actions.filter (·.name == "DHChal") :=
    List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr (congrArg Fact.name equal)⟩
  change p ∈ [R[30].actions[10]] at named
  obtain rfl := List.mem_singleton.mp named
  have exponent : cls (v σ "y") = cls b := Option.some.inj (col equal 1)
  obtain ⟨ep,he,τ,j,lt,accept,eq⟩ := fire.origin valid R[30].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[11],R[11].conclusions[1]),(R[32],R[32].conclusions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have owner : cls (pub τ "S") = cls peer := (Option.some.inj (col eq 1)).trans server
    have agree := (TamarinDyLean.generator_exponent ok (by decide) (by decide) (by decide) "g".toUTF8
      (a := v τ "y") (b := v σ "y") (built accept _) (built fire _) (Option.some.inj (col eq 2))).trans exponent
    change cls (v τ "y") = cls b at agree
    obtain ⟨ρ,l,enrolled,who,key⟩ := publicRegistration valid accept R[11].premises[1] (List.getElem_mem ..) rfl
      (owner := cls (pub τ "S")) (sk := fresh τ "ltkS") rfl rfl
    let x := R[11].actions[8].args[0]
    let m := arg x 1
    let lhs := arg m 0
    let pre := arg lhs 0
    let more := arg (arg (arg lhs 1) 1) 1
    have checked := adm.2 Eq_check_succeed.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ θs
    have yes := checked (x.inst τ) (T.built_term (by intro h; contradiction) accept.sorted x (by decide +kernel))
      (.app "true" []) (T.built_term (by intro h; contradiction) accept.sorted R[11].actions[8].args[1] (by decide +kernel))
      _ ((accept.firingAt valid).action R[11].actions[8] (List.getElem_mem ..))
    rcases origin valid adm accept (Nat.le_of_lt lt) R[11].premises[2] (List.getElem_mem ..)
      R[11].premises[2].args[0] (List.getElem_mem ..) (by decide +kernel) enrolled who key
      (pre.inst τ) (pub τ "exts") (more.inst τ) (Msg.cls_eq_iff.mpr yes) with rev | gen
    · left; unfold Revealed at rev; rwa [owner] at rev
    · right; unfold Generated at gen; rwa [owner,agree] at gen
  · have owner : cls (pub τ "S") = cls peer := (Option.some.inj (col eq 1)).trans server
    have agree := (TamarinDyLean.generator_exponent ok (by decide) (by decide) (by decide) "g".toUTF8
      (a := v τ "y") (b := v σ "y") (built accept _) (built fire _) (Option.some.inj (col eq 2))).trans exponent
    change cls (v τ "y") = cls b at agree
    obtain ⟨ρ,l,enrolled,who,key⟩ := publicRegistration valid accept R[32].premises[1] (List.getElem_mem ..) rfl
      (owner := cls (pub τ "S")) (sk := fresh τ "ltkS") rfl rfl
    let x := R[32].actions[7].args[0]
    let m := arg x 1
    let lhs := arg m 0
    let pre := arg lhs 0
    let more := arg (arg (arg lhs 1) 1) 1
    have checked := adm.2 Eq_check_succeed.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ θs
    have yes := checked (x.inst τ) (T.built_term (by intro h; contradiction) accept.sorted x (by decide +kernel))
      (.app "true" []) (T.built_term (by intro h; contradiction) accept.sorted R[32].actions[7].args[1] (by decide +kernel))
      _ ((accept.firingAt valid).action R[32].actions[7] (List.getElem_mem ..))
    rcases origin valid adm accept (Nat.le_of_lt lt) R[32].premises[2] (List.getElem_mem ..)
      R[32].premises[2].args[0] (List.getElem_mem ..) (by decide +kernel) enrolled who key
      (pre.inst τ) (pub τ "exts") (more.inst τ) (Msg.cls_eq_iff.mpr yes) with rev | gen
    · left; unfold Revealed at rev; rwa [owner] at rev
    · right; unfold Generated at gen; rwa [owner,agree] at gen

#tamarin_check_axioms proof
end TLS_13_secrets.kc_origin

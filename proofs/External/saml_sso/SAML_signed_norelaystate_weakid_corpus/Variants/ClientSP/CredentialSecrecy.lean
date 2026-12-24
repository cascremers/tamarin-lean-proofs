import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.CredentialChannel

namespace SAML_signed_norelaystate_weakid.Credentials
open Tamarin.Semantics GroundExecution Envelope TLS
open AssertionChannel (rules)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {tr : Trace FV PV E}

/-- The registration that allocated this credential also determines its recipient. -/
theorem recipient (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i ρ}
    (src : FiringAt T tr i R[5] ρ) {t r σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "Client_Registered_at_IdP")
    {peer id : Q} (fields : (p.inst E σ).args = [peer,id,cls (ρ ⟨"clientSecret",.fresh⟩)]) :
    peer = cls (ρ ⟨"IdP",.pub⟩) := by
  obtain ⟨ep,he,τ,u,_,before,eq⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(R[5],R[5].conclusions[0]),(R[6],R[6].conclusions[0]),(R[7],R[7].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals
    have same := (congrArg (fun f : GFact FV PV E => f.args) eq).trans fields
    change [cls (τ ⟨"IdP",.pub⟩),cls (τ ⟨"clientID",.fresh⟩),cls (τ ⟨"clientSecret",.fresh⟩)] = _ at same
    simp only [List.cons.injEq,and_true] at same
    have made := src.action R[5].actions[0] (List.getElem_mem ..)
    have time : i = u := by
      apply before.timeOfFreshAction (by decide +kernel) (x := cls (ρ ⟨"clientSecret",.fresh⟩)) _ 3
        (by change rules.all (·.freshArgument "Register_Client_at_IdP" 3) = true; decide +kernel) rfl made
      rw [← same.2.2]
      exact List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (n := 3) (by decide))
    rw [time] at made
  · have eq := Theory.sameTimeAction valid "Register_Client_at_IdP" (by decide +kernel) rfl rfl
      (before.action R[5].actions[0] (List.getElem_mem ..)) made
    have idp := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
    exact same.1.symm.trans idp
  · have mem := before.actionsAt made
    change R[5].actions[0].inst E ρ ∈ [R[6].actions[0].inst E τ] at mem
    have impossible := congrArg Fact.name (List.mem_singleton.mp mem)
    exact False.elim ((by decide : "Register_Client_at_IdP" ≠ "Adversary_Register_Client_at_IdP") impossible)
  · have mem := before.actionsAt made
    change R[5].actions[0].inst E ρ ∈ [R[7].actions[0].inst E τ] at mem
    have impossible := congrArg Fact.name (List.mem_singleton.mp mem)
    exact False.elim ((by decide : "Register_Client_at_IdP" ≠ "Register_Client_at_Compromised_IdP") impossible)

private theorem eligible (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i ρ tag}
    (src : FiringAt T tr i R[5] ρ) (allocated : ρ ⟨"clientSecret",.fresh⟩ = .fresh tag)
    {t r σ} (fire : FiringAt T tr t r σ) (member : r ∈ rules) (v : Var)
    (allowed : extra r (GuardedEnvelope.chosen true r (GuardedEnvelope.actual true (guard (cls (ρ ⟨"IdP",.pub⟩))) σ)) v = true) :
    GuardedEnvelope.env true tag (guard (cls (ρ ⟨"IdP",.pub⟩))) σ v = Exposure.clear := by
  classical
  have made := src.action R[5].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Register_Client_at_IdP" [cls (ρ ⟨"C",.pub⟩),cls (ρ ⟨"IdP",.pub⟩),
    cls (ρ ⟨"clientID",.fresh⟩),cls (ρ ⟨"clientSecret",.fresh⟩)]) i at made
  rw [allocated] at made
  simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
  rcases allowed with ind | ⟨⟨name,visible⟩,rfl⟩
  · have sort := ind
    simp only [Exposure.independent,Bool.and_eq_true,beq_iff_eq] at sort
    apply GuardedEnvelope.clear_of_fresh true fire v sort.1.1
    exact Exposure.independent_clear fire (by decide +kernel) (k := 3)
      (by change rules.all (·.freshArgument "Register_Client_at_IdP" 3) = true; decide +kernel) rfl made ind
  · have filtered : r ∈ rules.filter (fun x => x.name == R[26].name) :=
      List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
    change r ∈ [R[26]] at filtered
    obtain rfl := List.mem_singleton.mp filtered
    apply GuardedEnvelope.clear_of_fresh true fire _ rfl
    apply Exposure.clear_of_separate_fresh fire _ rfl tag
    intro same
    change cls (σ ⟨"clientSecret",.fresh⟩) = cls (.fresh tag) at same
    rw [← allocated] at same
    have idp := recipient valid src fire R[26].premises[2] (List.getElem_mem ..) rfl
      (peer := cls (σ ⟨"IdP",.pub⟩)) (id := cls (σ ⟨"clientID",.fresh⟩)) (by rw [← same]; rfl)
    let policy := GuardedEnvelope.actual true (guard (cls (ρ ⟨"IdP",.pub⟩))) σ
    have selected : policy R[26].conclusions[1].args[0] = true := by
      obtain ⟨agent,hp⟩ := fire.sorted ⟨"IdP",.pub⟩
      obtain ⟨n,hf⟩ := fire.sorted ⟨"clientID",.fresh⟩
      change σ ⟨"IdP",.pub⟩ = .pub agent at hp
      change σ ⟨"clientID",.fresh⟩ = .fresh n at hf
      change publicName (signingAlgebra.eval (σ ⟨"IdP",.pub⟩)) &&
        decide (cls (σ ⟨"IdP",.pub⟩) = cls (ρ ⟨"IdP",.pub⟩)) &&
        consent (.app "pair" [.pub "IAuthAndConsent".toUTF8,.app "pair" [signingAlgebra.eval (σ ⟨"clientID",.fresh⟩),_]]) = true
      rw [idp,hp,hf]
      change true && decide (_ = _) && true = true
      simp
    have included : R[26].conclusions[1].args[0] ∈ GuardedEnvelope.chosen true R[26] policy :=
      List.mem_filter.mpr ⟨by decide +kernel,selected⟩
    change (!((GuardedEnvelope.chosen true R[26] policy).contains R[26].conclusions[1].args[0])) = true at visible
    rw [List.contains_iff_mem.mpr included] at visible
    contradiction

theorem protectedInput {i ρ} (src : FiringAt T tr i R[5] ρ)
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr) (honest : ¬ Comp (tr := tr) (cls (ρ ⟨"IdP",.pub⟩)))
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    {tag} (allocated : ρ ⟨"clientSecret",.fresh⟩ = .fresh tag) :
    GuardedEnvelope.Safe true tag (guard (cls (ρ ⟨"IdP",.pub⟩))) (GuardedEnvelope.respects true _ _ (by decide +kernel)) cols
      (p.inst E σ) :=
  GuardedEnvelope.safePremise true _ cols extra (fun f m => permissible honest f m)
    (fun f m => eligible valid src allocated f m) fire p hp

end SAML_signed_norelaystate_weakid.Credentials

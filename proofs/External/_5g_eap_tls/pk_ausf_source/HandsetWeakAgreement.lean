import External._5g_eap_tls.pk_ausf_source.HandsetPeers

namespace «5G_EAP_TLS».HandsetWeakAgreement
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev name : Bool → String | false => "Commit" | true => "CommitConf"
abbrev role : Bool → String | false => "AUSF" | true => "UDM"
abbrev peer : Bool → String | false => "idAUSF" | true => "idUDM"
abbrev label (home : Bool) (x : M) := pair (lit "UE") (pair (lit (role home)) x)
private def tags (home : Bool) : List Tag := [⟨2,[.left],"UE"⟩,⟨2,[.right,.left],role home⟩]

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

abbrev Accepted (ex : Exe) (σ : GSubst FV PV) :=
  ∃ j τ, Execution.Fired T ex j R[26] τ ∧ cls (v τ "supi") = cls (v σ "supi") ∧
    cls (v τ "idAUSF") = cls (v σ "idAUSF") ∧ cls (v τ "idUDM") = cls (v σ "idUDM")

include valid in
theorem success {i0 σ0} (f0 : Execution.Fired T ex i0 R[30] σ0) : Accepted ex σ0 := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  exact ⟨i1,σ1,f1,Option.some.inj (col a1 6),Option.some.inj (col a1 3),Option.some.inj (col a1 2)⟩

include valid in
theorem confirmed {i0 σ0} (f0 : Execution.Fired T ex i0 R[35] σ0) : Accepted ex σ0 := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[30],R[30].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨j,τ,recv,sub,au,udm⟩ := success valid f1
  exact ⟨j,τ,recv,sub.trans (Option.some.inj (col a1 6)),au.trans (Option.some.inj (col a1 3)),
    udm.trans (Option.some.inj (col a1 2))⟩

include valid in
private theorem capture (late home : Bool) {ue id data : M} {t}
    (seen : ex.trace.actionOccursAt (row (name late) [cls ue,cls id,cls (label home data)]) t) :
    ∃ j τ, Execution.Fired T ex j R[26] τ ∧ cls (v τ "supi") = cls ue ∧ cls (v τ (peer home)) = cls id ∧
      ex.trace.actionOccursAt (row "Honest" [cls (v τ "idAUSF")]) t := by
  obtain ⟨ep,he,σ,i,fire,rfl,args⟩ := Execution.firedTagged valid signature seen (tags home) (by
    intro tag mem
    simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp [Tag.holds,label,field,fstPair,sndPair,lit,PubConst.const])
  cases late <;> cases home
  · change ep ∈ [(R[30],R[30].actions[10]),(R[30],R[30].actions[11])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    all_goals
      obtain ⟨j,τ,recv,sub,au,udm⟩ := success valid fire
      have honest := (fire.firingAt valid).action R[30].actions[15] (List.getElem_mem ..)
      change ex.trace.actionOccursAt (row "Honest" [cls (v σ "idAUSF")]) _ at honest
      rw [← au] at honest
      exact ⟨j,τ,recv,sub.trans (Option.some.inj (col args 0)),au.trans (Option.some.inj (col args 1)),honest⟩
  · change ep ∈ [(R[30],R[30].actions[12])] at he
    obtain rfl := List.mem_singleton.mp he
    all_goals
      obtain ⟨j,τ,recv,sub,au,udm⟩ := success valid fire
      have honest := (fire.firingAt valid).action R[30].actions[15] (List.getElem_mem ..)
      change ex.trace.actionOccursAt (row "Honest" [cls (v σ "idAUSF")]) _ at honest
      rw [← au] at honest
      exact ⟨j,τ,recv,sub.trans (Option.some.inj (col args 0)),udm.trans (Option.some.inj (col args 1)),honest⟩
  · change ep ∈ [(R[35],R[35].actions[4]),(R[35],R[35].actions[5]),(R[35],R[35].actions[6])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals
      obtain ⟨j,τ,recv,sub,au,udm⟩ := confirmed valid fire
      have honest := (fire.firingAt valid).action R[35].actions[12] (List.getElem_mem ..)
      change ex.trace.actionOccursAt (row "Honest" [cls (v σ "idAUSF")]) _ at honest
      rw [← au] at honest
      exact ⟨j,τ,recv,sub.trans (Option.some.inj (col args 0)),au.trans (Option.some.inj (col args 1)),honest⟩
  · change ep ∈ [(R[35],R[35].actions[2]),(R[35],R[35].actions[3])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    all_goals
      obtain ⟨j,τ,recv,sub,au,udm⟩ := confirmed valid fire
      have honest := (fire.firingAt valid).action R[35].actions[12] (List.getElem_mem ..)
      change ex.trace.actionOccursAt (row "Honest" [cls (v σ "idAUSF")]) _ at honest
      rw [← au] at honest
      exact ⟨j,τ,recv,sub.trans (Option.some.inj (col args 0)),udm.trans (Option.some.inj (col args 1)),honest⟩

include valid in
theorem agreement (adm : T.IsAdmissibleTrace ex.trace) (late home : Bool) {ue id data : M} {t}
    (seen : ex.trace.actionOccursAt (row (name late) [cls ue,cls id,cls (label home data)]) t) :
    (∃ x : M, x.Built T.sig ∧ ∃ u, ex.trace.actionOccursAt (row "Running" [cls id,cls ue,cls (label home x)]) u) ∨
    (∃ x : M, x.Built T.sig ∧ ∃ u, ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") x)]) u ∧
      ex.trace.actionOccursAt (row "Honest" [cls x]) t) := by
  obtain ⟨j,τ,recv,sub,who,honest⟩ := capture valid late home seen
  rcases HandsetPeers.starts valid adm recv with ⟨server,udm⟩ | ⟨k,_,leak⟩
  · apply Or.inl
    cases home
    · obtain ⟨l,ρ,fire,sub',id'⟩ := server
      rw [← who,← sub,← id',← sub']
      exact ⟨pair (lit "supi") (v ρ "supi"),T.built_term (by intro h; contradiction) fire.sorted
        (.app "pair" [.pub "supi",.var ⟨"supi",.msg⟩]) (by decide),_,(fire.firingAt valid).action R[16].actions[2] (List.getElem_mem ..)⟩
    · obtain ⟨l,ρ,fire,sub',id'⟩ := udm
      rw [← who,← sub,← id',← sub']
      exact ⟨pair (lit "supi") (v ρ "supi"),T.built_term (by intro h; contradiction) fire.sorted
        (.app "pair" [.pub "supi",.var ⟨"supi",.msg⟩]) (by decide),_,(fire.firingAt valid).action R[15].actions[10] (List.getElem_mem ..)⟩
  · exact Or.inr ⟨v τ "idAUSF",recv.sorted ⟨"idAUSF",.msg⟩,_,leak,honest⟩

end «5G_EAP_TLS».HandsetWeakAgreement

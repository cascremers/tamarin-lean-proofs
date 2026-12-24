import External._5g_eap_tls.pk_ausf_source.AuthenticatedHandset

namespace «5G_EAP_TLS».ServerHandsetAgreement
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev name : Bool → String | false => "Commit" | true => "CommitConf"
abbrev label (value : M) := pair (lit "AUSF") (pair (lit "UE") value)
private def tags : List Tag := [⟨2,[.left],"AUSF"⟩,⟨2,[.right,.left],"UE"⟩]
abbrev Handshake (ex : Exe) (ausf sub : Q) :=
  ∃ k τ, Execution.Fired T ex k R[24] τ ∧ cls (v τ "idAUSF") = ausf ∧ cls (v τ "supi") = sub

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
private theorem success {i σ} (send : Execution.Fired T ex i R[28] σ) :
    Handshake ex (cls (v σ "idAUSF")) (cls (v σ "supi")) := by
  obtain ⟨ep,he,τ,k,_,fire,eq⟩ := send.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a := congrArg (fun f : GFact FV PV E => f.args) eq
  exact ⟨k,τ,fire,Option.some.inj (col a 1),Option.some.inj (col a 9)⟩

include valid in
private theorem confirmed {i σ} (send : Execution.Fired T ex i R[32] σ) :
    Handshake ex (cls (v σ "idAUSF")) (cls (v σ "supi")) := by
  obtain ⟨ep,he,τ,k,_,fire,eq⟩ := send.origin valid R[32].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a := congrArg (fun f : GFact FV PV E => f.args) eq
  obtain ⟨j,ρ,prior,id,sub⟩ := success valid fire
  exact ⟨j,ρ,prior,id.trans (Option.some.inj (col a 1)),sub.trans (Option.some.inj (col a 9))⟩

include valid in
private theorem capture (late : Bool) {au ue data : M} {t}
    (seen : ex.trace.actionOccursAt (row (name late) [cls au,cls ue,cls (label data)]) t) :
    Handshake ex (cls au) (cls ue) ∧ ex.trace.actionOccursAt (row "Honest" [cls ue]) t := by
  obtain ⟨ep,he,σ,i,fire,rfl,args⟩ := Execution.firedTagged valid signature seen tags (by
    intro tag mem
    simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp [Tag.holds,label,field,fstPair,sndPair,lit,PubConst.const])
  cases late
  · change ep ∈ [(R[24],R[24].actions[2]),(R[24],R[24].actions[3]),(R[28],R[28].actions[5])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals
      have id : cls (v σ "idAUSF") = cls au := Option.some.inj (col args 0)
      have sub : cls (v σ "supi") = cls ue := Option.some.inj (col args 1)
      rw [← id,← sub]
    · exact ⟨⟨i,σ,fire,rfl,rfl⟩,(fire.firingAt valid).action R[24].actions[6] (List.getElem_mem ..)⟩
    · exact ⟨⟨i,σ,fire,rfl,rfl⟩,(fire.firingAt valid).action R[24].actions[6] (List.getElem_mem ..)⟩
    · exact ⟨success valid fire,(fire.firingAt valid).action R[28].actions[7] (List.getElem_mem ..)⟩
  · change ep ∈ [(R[32],R[32].actions[4]),(R[32],R[32].actions[5]),(R[32],R[32].actions[6])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals
      have id : cls (v σ "idAUSF") = cls au := Option.some.inj (col args 0)
      have sub : cls (v σ "supi") = cls ue := Option.some.inj (col args 1)
      rw [← id,← sub]
      exact ⟨confirmed valid fire,(fire.firingAt valid).action R[32].actions[9] (List.getElem_mem ..)⟩

include valid in
theorem agreement (adm : T.IsAdmissibleTrace ex.trace) (late : Bool) {au ue data : M} {t}
    (seen : ex.trace.actionOccursAt (row (name late) [cls au,cls ue,cls (label data)]) t) :
    (∃ x : M, x.Built T.sig ∧ ∃ u, ex.trace.actionOccursAt (row "Running" [cls ue,cls au,cls (label x)]) u) ∨
    (∃ u, ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") ue)]) u ∧ ex.trace.actionOccursAt (row "Honest" [cls ue]) t) := by
  obtain ⟨⟨i,σ,recv,id,sub⟩,honest⟩ := capture valid late seen
  rcases AuthenticatedHandset.source valid adm recv with ⟨j,τ,_,send,matched,subscriber⟩ | ⟨j,_,leak⟩
  · have party := matched.server.trans id
    have same := subscriber.trans sub
    refine Or.inl ⟨pair (lit "supi") (v τ "supi"),T.built_term (by intro h; contradiction) send.sorted
      (.app "pair" [.pub "supi",.var ⟨"supi",.msg⟩]) (by decide),((j+1 : Nat) : Rat),?_⟩
    rw [← party,← same]
    exact (send.firingAt valid).action R[22].actions[1] (List.getElem_mem ..)
  · have payload : cls (pair (lit "UE") (v σ "supi")) = cls (pair (lit "UE") ue) := pairClassCong rfl sub
    rw [payload] at leak
    exact Or.inr ⟨_,leak,honest⟩

end «5G_EAP_TLS».ServerHandsetAgreement

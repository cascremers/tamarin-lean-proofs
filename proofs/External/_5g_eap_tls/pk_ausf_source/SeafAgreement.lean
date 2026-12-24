import External._5g_eap_tls.pk_ausf_source.SessionKeyOrigin

namespace «5G_EAP_TLS».SeafAgreement
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev name : Bool → String | false => "Commit" | true => "CommitConf"
abbrev finishRule : Bool → Rule | false => R[29] | true => R[34]
abbrev commitRow (late : Bool) (sn au key : M) := row (name late) [cls sn,cls au,cls (label key)]
private def tags : List Tag := [⟨2,[.left],"SEAF"⟩,⟨2,[.right,.left],"AUSF"⟩,⟨2,[.right,.right,.left],"Kseaf"⟩]

private theorem tagged (sn au key : M) : ∀ t ∈ tags, t.holds [cls sn,cls au,cls (label key)] := by
  intro t member
  simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;>
    simp [Tag.holds,label,field,fstPair,sndPair,lit,PubConst.const]

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
private theorem capture (late : Bool) {sn au key : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (commitRow late sn au key) t) :
    ∃ i σ, Execution.Fired T ex i (finishRule late) σ ∧ t = ((i+1 : Nat) : Rat) ∧
      cls (v σ "idSN") = cls sn ∧ cls (v σ "idAUSF") = cls au ∧ cls (v σ "Kseaf") = cls key := by
  obtain ⟨ep,he,σ,i,fire,time,args⟩ := Execution.firedTagged valid signature seen tags (tagged sn au key)
  cases late
  · change ep ∈ [(R[29],R[29].actions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨i,σ,fire,time,Option.some.inj (col args 0),Option.some.inj (col args 1),labelInj (Option.some.inj (col args 2))⟩
  · change ep ∈ [(R[34],R[34].actions[4])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨i,σ,fire,time,Option.some.inj (col args 0),Option.some.inj (col args 1),labelInj (Option.some.inj (col args 2))⟩

include valid in
private theorem unique (late : Bool) {i j σ τ} (f : Execution.Fired T ex i (finishRule late) σ)
    (g : Execution.Fired T ex j (finishRule late) τ) (s : Schedule)
    (fst : cls (v σ "Kseaf") = cls s.key) (snd : cls (v τ "Kseaf") = cls s.key) : i = j := by
  cases late
  · apply LinearStages.unique (ready valid s) f g (p := R[29].premises[1]) (q := R[29].premises[1])
      (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl
    · rw [← fst]; exact packet (id := v σ "idUE") (sub := v σ "supi") rfl
    · rw [← snd]; exact packet (id := v τ "idUE") (sub := v τ "supi") rfl
  · exact LinearStages.unique (SessionKeyBudget.confirmed valid s) f g
      (p := R[34].premises[0]) (q := R[34].premises[0]) (List.getElem_mem ..) (List.getElem_mem ..)
      rfl rfl rfl rfl (congrArg some fst) (congrArg some snd)

include valid in
theorem agreement (late : Bool) {sn au key : M} {t} (seen : ex.trace.actionOccursAt (commitRow late sn au key) t) :
    (∃ u, ex.trace.actionOccursAt (row "Running" [cls au,cls sn,cls (label key)]) u ∧ u < t) ∧
    ∀ a b u, ex.trace.actionOccursAt (commitRow late a b key) u → u = t := by
  obtain ⟨i,σ,fire,rfl,snEq,auEq,keyEq⟩ := capture valid late seen
  have matching : Evidence ex i (cls (v σ "idSN")) (cls (v σ "idAUSF")) (cls (v σ "Kseaf")) := by
    cases late
    · exact accepted valid fire
    · exact SessionKeyOrigin.confirmed valid fire
  obtain ⟨s,hs,j,τ,lt,send,sn',au',k'⟩ := matching
  constructor
  · refine ⟨((j+1 : Nat) : Rat),?_,by exact_mod_cast Nat.add_lt_add_right lt 1⟩
    have observed := (send.firingAt valid).action R[28].actions[2] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Running" [cls (v τ "idAUSF"),cls (v τ "idSN"),cls (label (kdf (v τ "Ksession") (v τ "idSN")))]) _ at observed
    rw [au'.trans auEq,sn'.trans snEq,labelCong (k'.trans keyEq)] at observed
    exact observed
  · intro a b u other
    obtain ⟨j,ρ,next,rfl,_,_,eq⟩ := capture valid late other
    exact congrArg (fun n : Nat => ((n+1 : Nat) : Rat)) (unique valid late next fire s (eq.trans (hs.trans keyEq).symm) hs.symm)

end «5G_EAP_TLS».SeafAgreement

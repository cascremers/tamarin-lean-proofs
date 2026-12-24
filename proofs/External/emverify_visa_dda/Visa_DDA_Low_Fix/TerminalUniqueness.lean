import External.emverify_visa_dda.Visa_DDA_Low_Fix.Correspondence
import TamarinDyLean.ProtocolProofs.LinearStages

namespace Visa_DDA_Low_Fix.TerminalUniqueness
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates CardRecords TerminalFlow BankPath TerminalAgreement Correspondence
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

abbrev pdolOf (tx : m.Q) := leftQ (rightQ (rightQ (rightQ tx)))
abbrev nonceOf (d : m.Q) := TupleTags.field (List.replicate 6 .right) d
abbrev At (k : Nat) (d : m.Q) (xs : List m.Q) := xs[k]? = some d
abbrev TxAt (k : Nat) (d : m.Q) (xs : List m.Q) := xs[k]?.map pdolOf = some d

theorem pdolField (p a c d t x j : Message) : pdolOf (cls (rawTx p a c d t x j)) = cls d := by
  rw [liftTx]
  unfold pdolOf
  rw [rightQ_pair,rightQ_pair,rightQ_pair,leftQ_pair]

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- Each terminal allocates the unpredictable number inside its PDOL. Every
later terminal stage consumes the preceding linear state exactly once. -/
theorem processed (d : m.Q) : LinearStages.Single ex "Terminal_Ready_To_Send_AC_Visa" (At 2 d) := by
  have allocated := LinearStages.fresh valid (cleanFresh _) (nonceOf d)
  have started : LinearStages.Single ex "Terminal_Sent_GPO_Visa" (At 1 d) := by
    apply LinearStages.transfer valid allocated
    intro ep he i σ _ hit
    change ep ∈ [(R[40],R[40].conclusions[1]),(R[41],R[41].conclusions[1])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · refine ⟨by decide,R[40].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
      let pdol := R[40].conclusions[1].args[1]
      change some (cls (pdol.inst σ)) = some d at hit
      have proj : nonceOf (cls (pdol.inst σ)) = cls (fr σ "UN") :=
        TupleTags.field_sound (E := E) tags.fstEq tags.sndEq σ (List.replicate 6 .right) pdol (freshTerm "UN") rfl
      exact congrArg (fun x => [x]) (proj.symm.trans (congrArg nonceOf (Option.some.inj hit)))
    · refine ⟨by decide,R[41].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
      let pdol := R[41].conclusions[1].args[1]
      change some (cls (pdol.inst σ)) = some d at hit
      have proj : nonceOf (cls (pdol.inst σ)) = cls (fr σ "UN") :=
        TupleTags.field_sound (E := E) tags.fstEq tags.sndEq σ (List.replicate 6 .right) pdol (freshTerm "UN") rfl
      exact congrArg (fun x => [x]) (proj.symm.trans (congrArg nonceOf (Option.some.inj hit)))
  have read : LinearStages.Single ex "Terminal_Sent_ReadRecord_Visa" (At 1 d) := by
    apply LinearStages.transfer valid started
    intro ep he i σ _ hit
    change ep ∈ [(R[44],R[44].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide,R[44].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
  have cvm : LinearStages.Single ex "Terminal_Ready_For_CVM_Visa" (At 2 d) := by
    apply LinearStages.transfer valid read
    intro ep he i σ _ hit
    change ep ∈ [(R[47],R[47].conclusions[0]),(R[48],R[48].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact ⟨by decide,R[47].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
    · exact ⟨by decide,R[48].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
  apply LinearStages.transfer valid cvm
  intro ep he i σ _ hit
  change ep ∈ [(R[49],R[49].conclusions[0]),(R[50],R[50].conclusions[0]),(R[51],R[51].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨by decide,R[49].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
  · exact ⟨by decide,R[50].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
  · exact ⟨by decide,R[51].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩

include valid in
theorem ready (d : m.Q) : LinearStages.Single ex "Terminal_Received_AC_Visa" (TxAt 5 d) := by
  apply LinearStages.transfer valid (processed valid d)
  intro ep he i σ _ hit
  change ep ∈ [(R[52],R[52].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨by decide,R[52].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
  have eq : pdolOf (cls (tx52 σ)) = d := Option.some.inj hit
  exact congrArg some ((pdolField ..).symm.trans eq)

include valid in
private theorem consumed {a b : m.Q} {role data : Message} {u : Rat}
    (commit : ex.trace.actionOccursAt (row "Commit" [a,b,cls (payloadTag role "Terminal" data)]) u) :
    ∃ r σ i, ∃ p ∈ r.premises, Execution.Fired T ex i r σ ∧ u = ((i+1 : Nat) : Rat) ∧ p.persistent = false ∧
      p.name = "Terminal_Received_AC_Visa" ∧ TxAt 5 (pdolOf (cls data)) (p.inst E σ).args := by
  obtain ⟨ep,he,σ,i,finish,rfl,fields⟩ := Execution.firedTagged valid tags commit _ (destination role "Terminal" data)
  change ep ∈ [(R[53],R[53].actions[1]),(R[59],R[59].actions[1]),(R[59],R[59].actions[2])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals
    have tx := (splitPair (splitPair (Option.some.inj (col fields 2))).2).2
    first | exact ⟨_,_,_,R[53].premises[0],List.getElem_mem ..,finish,rfl,rfl,rfl,congrArg (fun v => some (pdolOf v)) tx⟩
          | exact ⟨_,_,_,R[59].premises[0],List.getElem_mem ..,finish,rfl,rfl,rfl,congrArg (fun v => some (pdolOf v)) tx⟩

include valid in
theorem unique {a b c d : m.Q} {role data : Message} {u v : Rat}
    (one : ex.trace.actionOccursAt (row "Commit" [a,b,cls (payloadTag role "Terminal" data)]) u)
    (two : ex.trace.actionOccursAt (row "Commit" [c,d,cls (payloadTag role "Terminal" data)]) v) : u = v := by
  obtain ⟨_,_,_,p,hp,f,rfl,lp,np,kp⟩ := consumed valid one
  obtain ⟨_,_,_,q,hq,g,rfl,lq,nq,kq⟩ := consumed valid two
  obtain rfl := LinearStages.unique (ready valid (pdolOf (cls data))) f g hp hq lp lq np nq kp kq
  rfl

end
end Visa_DDA_Low_Fix.TerminalUniqueness

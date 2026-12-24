import External.emverify_visa_dda.Visa_DDA_Low_Fix.BankAgreement
import External.emverify_visa_dda.Visa_DDA_Low_Fix.TerminalUniqueness

namespace Visa_DDA_Low_Fix.BankUniqueness
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates CardRecords TerminalFlow BankPath TerminalAgreement Correspondence TerminalUniqueness
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

/-- Only the request leg carries the purchase data from the terminal to the bank. -/
def Packet (d : m.Q) (xs : List m.Q) := ∃ (s t body : m.Q) (id : Message),
  xs = [s,t,cls (wire id "1"),body] ∧ pdolOf (leftQ body) = d

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem state (d : m.Q) : LinearStages.Single ex "Bank_Commits_Visa" (TxAt 2 d) := by
  have sent : LinearStages.Single ex "Send" (Packet d) := by
    apply LinearStages.transfer valid (processed valid d)
    intro ep he i σ _ hit
    obtain ⟨s,t,body,id,fields,key⟩ := hit
    obtain rfl := requestProducer he fields
    refine ⟨by decide,R[52].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
    have data : cls (pair (tx52 σ) (v σ "encPIN")) = body := Option.some.inj (col fields 3)
    rw [← data,liftPair (tx52 σ) _,leftQ_pair] at key
    exact congrArg some ((pdolField ..).symm.trans key)
  have received : LinearStages.Single ex "Recv" (Packet d) := by
    apply LinearStages.transfer valid sent
    intro ep he i σ _ hit
    change ep ∈ [(R[0],R[0].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide,R[0].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
  have checked : LinearStages.Single ex "Bank_Checked_AC_Visa" (TxAt 2 d) := by
    apply LinearStages.transfer valid received
    intro ep he i σ _ hit
    change ep ∈ [(R[54],R[54].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide,R[54].premises[0],List.getElem_mem ..,rfl,rfl,_,_,cls (pair (tx54 σ) (v σ "encPIN")),v σ "channelID",rfl,?_⟩
    rw [liftPair (tx54 σ) _,leftQ_pair]
    exact Option.some.inj hit
  apply LinearStages.transfer valid checked
  intro ep he i σ _ hit
  change ep ∈ [(R[56],R[56].conclusions[0]),(R[58],R[58].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨by decide,R[56].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
  · exact ⟨by decide,R[58].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩

include valid in
private theorem consumed {a b : m.Q} {role data : Message} {u : Rat}
    (commit : ex.trace.actionOccursAt (row "Commit" [a,b,cls (payloadTag role "Bank" data)]) u) :
    ∃ i σ, Execution.Fired T ex i R[57] σ ∧ u = ((i+1 : Nat) : Rat) ∧ cls (tx57 σ) = cls data := by
  obtain ⟨ep,he,σ,i,finish,rfl,fields⟩ := Execution.firedTagged valid tags commit _ (destination role "Bank" data)
  change ep ∈ [(R[57],R[57].actions[0]),(R[57],R[57].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals exact ⟨i,σ,finish,rfl,(splitPair (splitPair (Option.some.inj (col fields 2))).2).2⟩

include valid in
theorem unique {a b c d : m.Q} {role data : Message} {u v : Rat}
    (one : ex.trace.actionOccursAt (row "Commit" [a,b,cls (payloadTag role "Bank" data)]) u)
    (two : ex.trace.actionOccursAt (row "Commit" [c,d,cls (payloadTag role "Bank" data)]) v) : u = v := by
  obtain ⟨_,σ,f,rfl,x⟩ := consumed valid one
  obtain ⟨_,τ,g,rfl,y⟩ := consumed valid two
  obtain rfl := LinearStages.unique (state valid (pdolOf (cls data))) f g
    (List.getElem_mem (n := 0) (by decide)) (List.getElem_mem (n := 0) (by decide)) rfl rfl rfl rfl
    (congrArg (fun v => some (pdolOf v)) x) (congrArg (fun v => some (pdolOf v)) y)
  rfl

end
end Visa_DDA_Low_Fix.BankUniqueness

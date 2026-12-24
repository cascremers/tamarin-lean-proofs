import External.emverify_visa_dda.Visa_DDA_Low_Fix.Correspondence
import External.emverify_visa_dda.Visa_DDA_Low_Fix.BankIssuer

namespace Visa_DDA_Low_Fix.BankAgreement
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates CardRecords TerminalFlow BankPath TerminalAgreement Correspondence
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

private theorem bankMode (σ : GSubst FV PV) : isDDA (cls (tx57 σ)) := by
  change isDDA (cls (rawTx _ (pair (lit "DDA") _) _ _ _ _ _))
  rw [liftTx]
  unfold isDDA
  rw [rightQ_pair,leftQ_pair,liftPair (lit "DDA") _,leftQ_pair]

private theorem bankPAN (σ : GSubst FV PV) : leftQ (cls (tx57 σ)) = cls (fr σ "PAN") :=
  TupleTags.left_pair tags.fstEq _ _

variable {ex : m.Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
private theorem card {i σ} (finish : Execution.Fired T ex i R[57] σ) (no : ¬ Disclosed ex ((i+1 : Nat) : Rat)) :
    RunningBefore ex i (cls (fr σ "PAN")) (cls (pub σ "Bank")) (roleData "Card" "Bank" (cls (tx57 σ))) := by
  obtain ⟨j,τ,lt,sent,_,bank,_,tx⟩ := (bankCompletion valid finish).1
  have terminalCA := BankIssuer.terminal valid sent
  rw [bank] at terminalCA
  have bankCA : BankIssuer.Assigned ex (cls (pub σ "Bank")) (cls (pub σ "CA")) :=
    BankIssuer.issued valid finish R[57].premises[2] (List.getElem_mem ..) rfl
  have ca := BankIssuer.unique valid adm terminalCA bankCA
  have path := advance (terminalSend adm valid sent) lt
  change Confirmed ex i (cls (pub τ "CA")) (cls (pub τ "Bank")) (cls (tx52 τ)) at path
  rw [ca,bank,tx] at path
  have honestCA := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"CA",.pub⟩) rfl)
    ((finish.firingAt valid).action R[57].actions[2] (List.getElem_mem ..))
  have honestBank := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"Bank",.pub⟩) rfl)
    ((finish.firingAt valid).action R[57].actions[3] (List.getElem_mem ..))
  have honestPAN := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (freshTerm "PAN") rfl)
    ((finish.firingAt valid).action R[57].actions[5] (List.getElem_mem ..))
  have ev := path (bankMode σ) honestCA honestBank ((bankPAN σ).symm ▸ honestPAN)
  rw [bankPAN] at ev
  exact (cardRunning valid ev).2

include valid in
private theorem terminal {i σ} (finish : Execution.Fired T ex i R[57] σ) :
    RunningBefore ex i (cls (pub σ "Terminal")) (cls (pub σ "Bank")) (roleData "Terminal" "Bank" (cls (tx57 σ))) := by
  obtain ⟨j,τ,lt,sent,t,b,_,tx⟩ := (bankCompletion valid finish).1
  rw [← t,← b,← tx,← liftRole]
  exact ⟨((j+1 : Nat) : Rat),(sent.firingAt valid).action R[52].actions[0] (List.getElem_mem ..),
    by exact_mod_cast (show j+1 < i+1 by omega)⟩

include adm valid in
theorem agreement {a b : m.Q} {role data : Message} {u : Rat}
    (commit : ex.trace.actionOccursAt (row "Commit" [a,b,cls (payloadTag role "Bank" data)]) u) (no : ¬ Disclosed ex u) :
    ∃ t, ex.trace.actionOccursAt (row "Running" [b,a,cls (payloadTag role "Bank" data)]) t ∧ t < u := by
  obtain ⟨ep,he,σ,i,finish,rfl,fields⟩ := Execution.firedTagged valid tags commit _ (destination role "Bank" data)
  change ep ∈ [(R[57],R[57].actions[0]),(R[57],R[57].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    have first := Option.some.inj (col fields 0)
    have second := Option.some.inj (col fields 1)
    have third := Option.some.inj (col fields 2)
    rw [← first,← second,← third]
  · have result := card adm valid finish no
    rw [← liftRole] at result
    exact result
  · have result := terminal valid finish
    rw [← liftRole] at result
    exact result

end
end Visa_DDA_Low_Fix.BankAgreement

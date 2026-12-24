import External.emverify_visa_dda.Visa_DDA_Low_Fix.AcceptedCryptograms

namespace Visa_DDA_Low_Fix.DeclineChecks
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates CardRecords TerminalFlow BankPath TerminalAgreement AcceptedCryptograms
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

variable {ex : m.Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
theorem accepted {u : Rat} {tx : m.Q} (seen : ex.trace.actionOccursAt (row "TerminalAccepts" [tx]) u) (no : ¬ Disclosed ex u) :
    goodTx ex tx := by
  obtain ⟨ep,he,σ,i,finish,rfl,fields⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[53],R[53].actions[0]),(R[59],R[59].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    have data : cls (txLocal σ) = tx := Option.some.inj (col (congrArg Fact.args fields) 0)
    rw [← data]
  · have ca := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"CA",.pub⟩) rfl)
      ((finish.firingAt valid).action R[53].actions[2] (List.getElem_mem ..))
    have bank := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"Bank",.pub⟩) rfl)
      ((finish.firingAt valid).action R[53].actions[3] (List.getElem_mem ..))
    have pan := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (freshTerm "PAN") rfl)
      ((finish.firingAt valid).action R[53].actions[5] (List.getElem_mem ..))
    exact ofEvidence valid (localCard valid adm finish R[53].premises[0] (List.getElem_mem ..) rfl
      (cid := cls (lit "TC")) (nonce := cls (v σ "nc")) rfl ca bank pan)
  · have ca := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"CA",.pub⟩) rfl)
      ((finish.firingAt valid).action R[59].actions[3] (List.getElem_mem ..))
    have bank := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"Bank",.pub⟩) rfl)
      ((finish.firingAt valid).action R[59].actions[4] (List.getElem_mem ..))
    have pan := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (freshTerm "PAN") rfl)
      ((finish.firingAt valid).action R[59].actions[6] (List.getElem_mem ..))
    exact ofEvidence valid (localCard valid adm finish R[59].premises[0] (List.getElem_mem ..) rfl
      (cid := cls (lit "ARQC")) (nonce := cls (v σ "nc")) rfl ca bank pan)

abbrev correct (σ : GSubst FV PV) (field : String) := call "MAC" (ks (fr σ "MK") (v σ "ATC"))
  (pair (v σ field) (pair (v σ "AIP") (pair (v σ "ATC") (v σ "IAD"))))
abbrev declinedTx (σ : GSubst FV PV) (field : String) := rawTx (fr σ "PAN") (v σ "AIP") (v σ "CVM") (v σ field)
  (v σ "ATC") (v σ "AC") (v σ "IAD")

include adm valid in
private theorem mismatch {i r σ} (finish : Execution.Fired T ex i r σ) (field : String) (slot : shared ∈ r.premises)
    (neq : ex.trace.actionOccursAt (row "NEq" [cls (correct σ field),cls (v σ "AC")]) ((i+1 : Nat) : Rat))
    (h : goodTx ex (cls (declinedTx σ field))) : False := by
  change goodTx ex (cls (rawTx _ _ _ _ _ _ _)) at h
  rw [liftTx] at h
  obtain ⟨k,reg,computed⟩ := (components ..).1 h
  have key := uniqueKey valid reg (registered valid finish slot)
  rw [key] at computed
  have eq : cls (v σ "AC") = cls (correct σ field) := computed.trans (macLift ..).symm
  rw [← eq] at neq
  let base : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨base.subst,fun _ => 0⟩
  have law := adm.2 not_equal.deep (List.getElem_mem (l := T.restrictions) (n := 1) (by decide)) θ base.sorted
  exact law (v σ "AC") (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"AC",.msg⟩) rfl) _ neq

include adm valid in
theorem declined {u : Rat} {tx : m.Q} (seen : ex.trace.actionOccursAt (row "BankDeclines" [tx]) u) : ¬ goodTx ex tx := by
  obtain ⟨ep,he,σ,i,finish,rfl,fields⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[36],R[36].actions[1]),(R[55],R[55].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have eq : cls (declinedTx σ "X") = tx := Option.some.inj (col (congrArg Fact.args fields) 0)
    rw [← eq]
    exact mismatch adm valid finish "X" (List.getElem_mem (n := 1) (by decide)) ((finish.firingAt valid).action R[36].actions[0] (List.getElem_mem ..))
  · have eq : cls (declinedTx σ "PDOL") = tx := Option.some.inj (col (congrArg Fact.args fields) 0)
    rw [← eq]
    exact mismatch adm valid finish "PDOL" (List.getElem_mem (n := 1) (by decide)) ((finish.firingAt valid).action R[55].actions[0] (List.getElem_mem ..))

end
end Visa_DDA_Low_Fix.DeclineChecks

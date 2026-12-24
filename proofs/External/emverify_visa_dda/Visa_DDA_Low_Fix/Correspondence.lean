import External.emverify_visa_dda.Visa_DDA_Low_Fix.TerminalAgreement

namespace Visa_DDA_Low_Fix.Correspondence
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates CardRecords TerminalFlow BankPath TerminalAgreement
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def payloadTag (role : Message) (target : String) (data : Message) := pair role (pair (lit target) data)

theorem destination {a b : m.Q} (role : Message) (target : String) (data : Message) :
    ∀ tag ∈ [⟨2,[.right,.left],target⟩], TupleTags.Tag.holds tag [a,b,cls (payloadTag role target data)] := by
  intro tag h
  obtain rfl := List.mem_singleton.mp h
  exact congrArg some ((congrArg leftQ (TupleTags.right_pair tags.sndEq role (pair (lit target) data))).trans (TupleTags.left_pair tags.fstEq (lit target) data))

theorem terminalAgreement {ex : m.Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {a b : m.Q} {role data : Message} {u : Rat}
    (commit : ex.trace.actionOccursAt (row "Commit" [a,b,cls (payloadTag role "Terminal" data)]) u) (no : ¬ Disclosed ex u) :
    ∃ t, ex.trace.actionOccursAt (row "Running" [b,a,cls (payloadTag role "Terminal" data)]) t ∧ t < u := by
  obtain ⟨ep,he,σ,i,finish,rfl,fields⟩ := Execution.firedTagged valid tags commit _ (destination role "Terminal" data)
  change ep ∈ [(R[53],R[53].actions[1]),(R[59],R[59].actions[1]),(R[59],R[59].actions[2])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals
    have first := Option.some.inj (col fields 0)
    have second := Option.some.inj (col fields 1)
    have third := Option.some.inj (col fields 2)
    rw [← first,← second,← third]
  · have ca := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"CA",.pub⟩) rfl)
      ((finish.firingAt valid).action R[53].actions[2] (List.getElem_mem ..))
    have bank := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"Bank",.pub⟩) rfl)
      ((finish.firingAt valid).action R[53].actions[3] (List.getElem_mem ..))
    have pan := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (freshTerm "PAN") rfl)
      ((finish.firingAt valid).action R[53].actions[5] (List.getElem_mem ..))
    have card := localCard valid adm finish R[53].premises[0] (List.getElem_mem ..) rfl (cid := cls (lit "TC")) (nonce := cls (v σ "nc")) rfl ca bank pan
    have result := (cardRunning valid card).1
    rw [← liftRole] at result
    exact result
  · have ca := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"CA",.pub⟩) rfl)
      ((finish.firingAt valid).action R[59].actions[3] (List.getElem_mem ..))
    have bank := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (.var ⟨"Bank",.pub⟩) rfl)
      ((finish.firingAt valid).action R[59].actions[4] (List.getElem_mem ..))
    have pan := cleanOfHonest no (T.built_term (by intro h; contradiction) finish.sorted (freshTerm "PAN") rfl)
      ((finish.firingAt valid).action R[59].actions[6] (List.getElem_mem ..))
    have card := localCard valid adm finish R[59].premises[0] (List.getElem_mem ..) rfl (cid := cls (lit "ARQC")) (nonce := cls (v σ "nc")) rfl ca bank pan
    have result := (cardRunning valid card).1
    rw [← liftRole] at result
    exact result
  · have result := bankRunning valid finish
    rw [← liftRole] at result
    exact result

end Visa_DDA_Low_Fix.Correspondence

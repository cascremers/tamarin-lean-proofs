import ProofReuse.GJM.CleanupCommands

namespace GjmFairnessCommands
open Lean Elab Command

private def budgets := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmReceiptBudgets.lean"
private def messages := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmFairnessMessages.lean"
private def preservation := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmFairnessPreservation.lean"
private def sessions := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmFairnessSessions.lean"
private def evidence := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmFairnessEvidence.lean"
private def result := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmA2b2InitiatorFairnessProofs.lean"

private def between (src first last : String) : CommandElabM String := do
  let [_,tail] := src.splitOn first | throwError "expected {first} in GJM template"
  let [body,_] := tail.splitOn last | throwError "expected {last} in GJM template"
  return first ++ body

/-- Only the message interpretation and the contract lock are shared with receipt
uniqueness. Session choices are checked separately against each export. -/
private def algebra : CommandElabM Unit := do
  GjmCleanupCommands.algebra
  let ct ← between budgets "abbrev pair (" "def delivery ("
  let lock ← between budgets "abbrev Locked (" "/-- A lock carries"
  SharedProofCommands.check "GJM fairness locks"
    ("namespace GJMLocks.Response\nopen Tamarin.Semantics\nnoncomputable section\n" ++
      ct ++ lock ++ "\nend\nend GJMLocks.Response")
  let [_,body] := messages.splitOn "\nnamespace GJMLocks.Fairness" | throwError "expected fairness algebra"
  SharedProofCommands.check "GJM fairness messages" ("namespace GJMLocks.Fairness" ++ body)

/-- The responder timeliness export adds two start markers and a trusted-party
marker. Preserve the affected states and shift the subsequent rule references. -/
private def withMarkers (src : String) : String := Id.run do
  let mut s := src
  for (i,j) in [(106,109),(105,108),(95,98),(88,90),(81,83)] do
    s := s.replace s!"R[{i}]" s!"R[{j}]"
  s := s.replace "[81]" "[83]"
  s := s.replace "[14, 19, 25, 30, 88, 95]" "[14, 19, 25, 30, 90, 98]"
  s := s.replace "[14,19,25,30,88,95]" "[14,19,25,30,90,98]"
  s := s.replace "\"State_111111211111\", \"State_111112211111\""
    "\"State_111111211111\", \"State_1111112111111\", \"State_1111122111111\""
  s := s.replace "\"State_11111221111\", \"State_111112211111\""
    "\"State_11111221111\", \"State_111112211111\", \"State_1111122111111\""
  s := s.replace "Fire H.ex i R[90] σ) : Locked H i (terms (parties σ)) := by\n  refine ⟨value σ \"lock6\""
    "Fire H.ex i R[90] σ) : Locked H i (terms (parties σ)) := by\n  refine ⟨value σ \"lock7\""
  return s

def initiator (markers : Bool := false) : CommandElabM Unit := do
  algebra
  for (name,src) in [("preservation",preservation),("session choices",sessions),
      ("signature evidence",evidence),("conclusion",result.replace "theorem fullfairnessA_proof" "theorem initiatorFairness")] do
    SharedProofCommands.check ("GJM fairness " ++ name) (if markers then withMarkers src else src)

end GjmFairnessCommands

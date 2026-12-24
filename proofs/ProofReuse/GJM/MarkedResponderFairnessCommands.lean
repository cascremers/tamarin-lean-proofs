import ProofReuse.GJM.ResponderFairnessCommands

namespace GjmMarkedResponderFairnessCommands
open Lean Elab Command
private def evidence := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmResponderFairnessEvidence.lean"
private def result := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/GJMLocks_fakepcs_fairnessB/GjmFairnessBResponderFairnessProofs.lean"

/-- The two start markers and the trusted-party marker shift these rule
references. Check every source, predecessor, signature, and event again. -/
private def marked (src : String) : String := Id.run do
  let mut s := src
  for (i,j) in [(106,109),(105,108),(95,98),(88,90),(77,79),(73,75),(72,74),
      (67,69),(64,65),(59,60),(55,56),(54,55),(49,50)] do
    s := s.replace s!"R[{i}]" s!"R[{j}]"
  return s.replace "[46,64]" "[46,65]" |>.replace "[49,59,67,77,88,95]" "[50,60,69,79,90,98]"

def check : CommandElabM Unit := do
  GjmResponderFairnessCommands.preservation true
  let [_,body] := evidence.splitOn "\nnamespace GJMLocks.Fairness.Responder" | throwError "expected responder evidence"
  SharedProofCommands.check "GJM marked responder evidence" (marked ("namespace GJMLocks.Fairness.Responder" ++ body))
  SharedProofCommands.check "GJM marked responder fairness" (marked (result.replace "theorem fullfairnessB_proof" "theorem responderFairness"))

end GjmMarkedResponderFairnessCommands

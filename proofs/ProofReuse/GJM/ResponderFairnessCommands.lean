import Distribution.Shared.SharedProofCommands

namespace GjmResponderFairnessCommands
open Lean Elab Command
private def source := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/Shared/GjmFairnessPreservation.lean"

private def standard := "def guards : Phase → List String\n  | .startB => [\"State_111111111111\", \"State_1111111111111\", \"State_11111121111\",\n      \"State_111111211111\", \"State_11111121111111\", \"State_111111211111111\",\n      \"State_1111112111111111\", \"State_11111122111\", \"State_111111221111\",\n      \"State_11111122111111\", \"State_111111221111111\", \"State_1111112211111111\",\n      \"State_111112211\", \"State_1111122111\", \"State_111112221\",\n      \"State_1111122211\", \"State_11111222111\", \"State_111112221111\",\n      \"State_11111222111111\", \"State_11111222111121\"]\n  | .plainB => [\"State_111111211111111\", \"State_1111112111111111\", \"State_111111221111111\",\n      \"State_1111112211111111\", \"State_1111122111\", \"State_1111122211\",\n      \"State_11111222111\", \"State_111112221111\", \"State_11111222111111\",\n      \"State_11111222111121\"]\n  | .abort => [\"State_111112111\", \"State_1111121111\", \"State_11111211111\",\n      \"State_111112111111\"]\n  | _ => []\n\ndef barriers : Phase → List Nat\n  | .startB => [46, 64]\n  | .plainB => [49, 59, 67,\n      77, 88, 95]\n  | .abort => [81]\n  | _ => []\n"
private def marked := "def guards : Phase → List String\n  | .startB => [\"State_111111111111\", \"State_1111111111111\", \"State_11111121111\",\n      \"State_111111211111\", \"State_1111112111111\", \"State_111111211111111\",\n      \"State_1111112111111111\", \"State_11111121111111111\", \"State_11111122111\",\n      \"State_111111221111\", \"State_1111112211111\", \"State_111111221111111\",\n      \"State_1111112211111111\", \"State_11111122111111111\", \"State_111112211\",\n      \"State_1111122111\", \"State_11111221111\", \"State_111112221\",\n      \"State_1111122211\", \"State_11111222111\", \"State_111112221111\",\n      \"State_11111222111111\", \"State_11111222111121\"]\n  | .plainB => [\"State_1111112111111111\", \"State_11111121111111111\", \"State_1111112211111111\",\n      \"State_11111122111111111\", \"State_1111122111\", \"State_11111221111\",\n      \"State_1111122211\", \"State_11111222111\", \"State_111112221111\",\n      \"State_11111222111111\", \"State_11111222111121\"]\n  | .abort => [\"State_111112111\", \"State_1111121111\", \"State_11111211111\",\n      \"State_111112111111\"]\n  | _ => []\n\ndef barriers : Phase → List Nat\n  | .startB => [46, 65]\n  | .plainB => [50, 60, 69,\n      79, 90, 98]\n  | .abort => [83]\n  | _ => []\n"

/-- Recheck the signature flow for the responder. The marked export adds
a control state for each explicit responder-start marker. -/
def preservation (hasMarkers : Bool := false) : CommandElabM Unit := do
  let [head,tail] := source.splitOn "def guards :" | throwError "expected GJM state guards"
  let [_,body] := tail.splitOn "def corruptStates" | throwError "expected GJM corruption states"
  let src := head ++ (if hasMarkers then marked else standard) ++ "\ndef corruptStates" ++ body
  let src := src.replace "GJMLocks.Fairness" "GJMLocks.Fairness.Responder"
  let src := src.replace "fair_safe" "responder_safe" |>.replace "check_gjm_fairness" "check_responder_fairness"
  let src := src.replace "(Phase.startA,\"startA\"), (.plainA,\"plainA\")" "(Phase.startB,\"startB\"), (.plainB,\"plainB\")"
  SharedProofCommands.check "GJM responder signature flow" src

end GjmResponderFairnessCommands

import ProofReuse.LAK06.PrintedInvariant

namespace PrintedStateLAK06Copies
open Lean Elab Command

/-- Check each of the printed rule systems with its own signature and rule types. -/
def invariant : CommandElabM Unit := do
  let src := include_str "../../Distribution/examples/csf18_xor/LAK06_state_proof_executability/PrintedStateLAK06TagAgreementProofs.lean"
  let [_,tail] := src.splitOn "namespace LAK06_state_proof_executability.TagAgreement\n"
    | throwError "expected the printed proof namespace"
  let [code,_] := tail.splitOn "\ntheorem noninjectiveagreementTAG_proof"
    | throwError "expected the tag agreement declaration"
  SharedProofCommands.check "printed LAK06 invariant" code

end PrintedStateLAK06Copies

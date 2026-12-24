import ProofReuse.Commands

namespace StateLAK06Copies
open Lean Elab Command

/-- Recheck the stateful proof in the namespace of the selected theory. -/
def body (src : String) : CommandElabM Unit := do
  let [_,tail] := src.splitOn "namespace LAK06_state.TagAgreement\n"
    | throwError "expected the LAK06 proof namespace"
  let [code,_] := tail.splitOn "\nend LAK06_state.TagAgreement"
    | throwError "expected the end of the LAK06 proof namespace"
  SharedProofCommands.check "stateful LAK06 tag agreement" code

def algebra : CommandElabM Unit := body (include_str "../../Distribution/Shared/StateLAK06AgreementAlgebra.lean")
def invariant : CommandElabM Unit := body (include_str "../../Distribution/Shared/StateLAK06AgreementInvariant.lean")

end StateLAK06Copies

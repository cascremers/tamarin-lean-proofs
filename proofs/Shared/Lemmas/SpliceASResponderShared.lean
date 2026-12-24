import Distribution.Shared.SharedProofCommands

namespace SpliceASResponderShared
open Lean Elab Command

private def proofText := include_str "../../Distribution/examples/features/auto_sources/spore/SpliceAS_2/SpliceAS2ResponderInvariant.lean"

/-- Elaborate the shared invariant declarations in the third SPLICE/AS model. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let [_, tail] := proofText.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body, _] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "SpliceAS2ResponderInvariant.lean" (start ++ body)

end SpliceASResponderShared

import Distribution.Shared.SharedProofCommands

namespace WideMouthedFrogShared
open Lean Elab Command

private def proofText := include_str "../../Distribution/examples/features/auto_sources/spore/Wide_Mouthed_Frog/WideMouthedFrogInvariant.lean"

/-- Elaborate the shared invariant declarations in the extended model. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let [_, tail] := proofText.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body, _] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "WideMouthedFrogInvariant.lean" (start ++ body)

end WideMouthedFrogShared

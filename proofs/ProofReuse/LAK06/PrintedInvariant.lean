import ProofReuse.LAK06.StateCopies

namespace PrintedStateLAK06Commands
open Lean Elab Command

/-- State and trace invariants shared with the unprinted theory. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let src := include_str "../../Distribution/Shared/LAK06/StateAgreementInvariant.lean"
  let _ :: tail :: rest := src.splitOn ("\n" ++ start) | throwError "expected {start}"
  let tail := String.intercalate ("\n" ++ start) (tail :: rest)
  let [body,_] := tail.splitOn ("\n" ++ stop) | throwError "expected {stop} after {start}"
  SharedProofCommands.check "stateful LAK06 invariant" (start ++ body)

end PrintedStateLAK06Commands

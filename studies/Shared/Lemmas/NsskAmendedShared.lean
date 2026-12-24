import Distribution.Shared.SharedProofCommands

namespace NsskAmendedShared
open Lean Elab Command

private def proofText := include_str "../../Distribution/examples/features/auto_sources/spore/Nssk/NsskSessionInvariant.lean"

/-- The extra exchange shifts the four authenticated message tags from 2–5 to 4–7. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let [_, tail] := proofText.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body, _] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  let text := [("5","7"),("4","6"),("3","5"),("2","4")].foldl
    (fun s (old, newTag) => s.replace old.quote newTag.quote) (start ++ body)
  SharedProofCommands.check "NsskSessionInvariant.lean" text

end NsskAmendedShared

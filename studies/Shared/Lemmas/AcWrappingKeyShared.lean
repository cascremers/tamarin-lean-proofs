import Distribution.Shared.SharedProofCommands

namespace AcWrappingKeyShared
open Lean Elab Command

inductive Variant where
  | gcm
  | siv

private def proofText : Variant → String
  | .gcm => include_str "../../Distribution/examples/csf19_wrapping/gcm/Csf19GcmKeyProofs.lean"
  | .siv => include_str "../../Distribution/examples/csf19_wrapping/siv/Csf19SivKeyProofs.lean"

/-- Recheck the key invariant and fresh-key argument against the selected AC theory. Its
    public constructor for counters is named `add` and uses the user-multiset proof kit. -/
def reuse (model : Variant) (start stop : String) : CommandElabM Unit := do
  let [_, tail] := (proofText model).splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body, _] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  let decls := (start ++ body)
    |>.replace "app_publishable sig_known \"union\"" "app_publishableAC sig_knownAC \"add\""
    |>.replace "app_publishable sig_known " "app_publishableAC sig_knownAC "
  SharedProofCommands.check "CSF19 wrapping key proofs" decls

end AcWrappingKeyShared

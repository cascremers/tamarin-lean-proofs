import ProofReuse.Commands

namespace StateLAK06Commands
open Lean Elab Command

inductive Source | algebra | invariant

/-- Use the same normal form, occurrence relation and prefix checks for both
LAK06 models. The stateful model has hashed keys and two reader rules. -/
def reuse (part : Source) (start stop : String) : CommandElabM Unit := do
  let src := match part with
    | .algebra => include_str "../../Distribution/Shared/LAK06/FeatureAgreementAlgebra.lean"
    | .invariant => include_str "../../Distribution/Shared/LAK06/FeatureAgreementInvariant.lean"
  let [_,tail] := src.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body,_] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "LAK06 tag agreement" (start ++ body)

end StateLAK06Commands

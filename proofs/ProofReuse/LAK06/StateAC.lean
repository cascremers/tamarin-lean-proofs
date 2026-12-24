import ProofReuse.LAK06.AC

namespace AcStateLAK06Commands
open Lean Elab Command

inductive Source | algebra | invariant | printed | named

/-- Recheck the stateful chain and tag agreement arguments with named XOR. -/
def reuse (part : Source) (start stop : String) : CommandElabM Unit := do
  let src := match part with
    | .algebra => include_str "../../Distribution/Shared/LAK06/StateAgreementAlgebra.lean"
    | .invariant => include_str "../../Distribution/Shared/LAK06/StateAgreementInvariant.lean"
    | .printed => include_str "../../Distribution/examples/csf18_xor/LAK06_state_proof_executability/PrintedStateLAK06TagAgreementProofs.lean"
    | .named => include_str "../../Distribution/examples/csf26_ac/jcs19_xor_UD/Shared/AcLAK06Agreement.lean"
  let _ :: tail :: rest := src.splitOn ("\n" ++ start) | throwError "expected {start}"
  let tail := String.intercalate ("\n" ++ start) (tail :: rest)
  let [body,_] := tail.splitOn ("\n" ++ stop) | throwError "expected {stop} after {start}"
  let code := start ++ body
  let result := match part with
    | .named => code
    | _ => AcLAK06Commands.port code [
        ("run_cmd StateLAK06Commands.", "run_cmd AcLAK06Commands."),
        ("run_cmd PrintedStateLAK06Commands.reuse", "run_cmd AcStateLAK06Commands.reuse .invariant"),
        ("xorArgs_of_none ", "xorArgs_of_noneU "), ("xor3_perm ", "xor3_permU "),
        ("xor(", "xorr("), ("xorNode", "sumNode"),
        ("tuple_args_publishable sig_known", "tuple_args_publishableAC sig_knownAC")]
  SharedProofCommands.check "stateful LAK06 named XOR" result

end AcStateLAK06Commands

import Distribution.Shared.SharedProofCommands

namespace AcLD07Shared
open Lean Elab Command

private def proof := include_str "../../Distribution/examples/jcs19_xor/LD07_proof_WA_attack/XorLD07WAAttackAliveProofs.lean"

/-- Re-elaborate the RFID invariant against the printed AC model. Its normal form uses
`xorr` and `zeroo` for the printed exclusive-or operator and its unit. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let [_,tail] := proof.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body,_] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  let text := (start ++ body)
    |>.replace "mkXor_good" "mkXor_goodU"
    |>.replace "mkXor [" "mkXorU ["
    |>.replace "count_atom " "count_atomU "
    |>.replace "xor(" "xorr("
    |>.replace "xorArgs_Invariant'" "sumComponent"
    |>.replace "xorArgs" "xorArgsU"
    |>.replace "count_xor2_atoms" "count_xor2_atomsU"
    |>.replace "count_xor2 " "count_xor2U "
    |>.replace "tuple_args_publishable sig_known" "tuple_args_publishableAC sig_knownAC"
  SharedProofCommands.check "LD07 AC authentication" text

end AcLD07Shared

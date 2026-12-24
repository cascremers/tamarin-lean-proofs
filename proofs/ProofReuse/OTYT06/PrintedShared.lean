import Distribution.Shared.SharedProofCommands

namespace FeatureOTYT06PrintedShared
open Lean Elab Command

private def feature := include_str "../../Distribution/examples/features/xor/OTYT06/FeatureOTYT06RecentTagProofs.lean"
private def journal := include_str "../../Distribution/examples/jcs19_xor/OTYT06/XorOTYT06Jcs19AliveProofs.lean"

private def between (source start stop : String) : CommandElabM String := do
  let [_,tail] := source.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body,_] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  return start ++ body

/-- The printed source orders the summands in its tag hash, key update and
reader output differently. Recheck the invariant for those three rules. -/
def invariant : CommandElabM Unit := do
  let body ← between feature "#tamarin_proof_traces" "theorem recentalive_tag_proof"
  let tag ← between journal "theorem tag1_ok" "theorem reader2_ok"
  SharedProofCommands.check "OTYT06 printed rules" <| body.replace
    "run_cmd AcOTYT06Shared.original \"theorem tag1_ok\" \"theorem reader2_ok\"" tag
    |>.replace "xor_Invariant hx h1'.1" "xor_Invariant h1'.1 hx"
    |>.replace "xor_Invariant h2.2 h1.1" "xor_Invariant h1.1 h2.2"
    |>.replace "keys_pub (rkey_later hle h2.2) ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩"
      "keys_pub ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩ (rkey_later hle h2.2)"
    |>.replace "xor_Invariant (Bytes.Invariant.mono_fast _ _ _ hle h2.2) (Bytes.Publishable.mono_fast _ _ _ hle h1).1"
      "xor_Invariant (Bytes.Publishable.mono_fast _ _ _ hle h1).1 (Bytes.Invariant.mono_fast _ _ _ hle h2.2)"

end FeatureOTYT06PrintedShared

import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProtocolProofs.ProofSetup

namespace AcOTYT06Shared
open Lean Elab Command

private def proof := include_str "../../Distribution/examples/jcs19_xor/OTYT06/XorOTYT06Jcs19AliveProofs.lean"

/-- Recheck a contiguous set of declarations from the journal model in a variant. -/
def original (start stop : String) : CommandElabM Unit := do
  let [_,tail] := proof.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body,_] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "OTYT06 tag authentication" (start ++ body)

/-- Recheck the journal proof with the named XOR normalizer. The printed model
reverses the order of the two arguments in each of the tag rules and the reader output. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let [_,tail] := proof.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body,_] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  let text := (start ++ body)
    |>.replace "xor(" "xorr("
    |>.replace "xorArgs_Invariant'" "sumComponent"
    |>.replace "xorArgs_of_none" "xorArgs_of_noneU"
    |>.replace "xorArgs " "xorArgsU "
    |>.replace "mkXor [" "mkXorU ["
    |>.replace "mkXor_publishable_of" "publicOfPads"
    |>.replace "padCount_mkXor" "padParity"
    |>.replace "not_pub_of_padCount" "oddSecret"
    |>.replace "count_xor2_atoms" "count_xor2_atomsU"
    |>.replace "xor_Invariant hx h1'.1" "xor_Invariant h1'.1 hx"
    |>.replace "xor_Invariant h2.2 h1.1" "xor_Invariant h1.1 h2.2"
    |>.replace "keys_pub (rkey_later hle h2.2) ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩"
      "keys_pub ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩ (rkey_later hle h2.2)"
    |>.replace "xor_Invariant (Bytes.Invariant.mono_fast _ _ _ hle h2.2) (Bytes.Publishable.mono_fast _ _ _ hle h1).1"
      "xor_Invariant (Bytes.Publishable.mono_fast _ _ _ hle h1).1 (Bytes.Invariant.mono_fast _ _ _ hle h2.2)"
  SharedProofCommands.check "OTYT06 AC authentication" text

set_option hygiene false in
elab "#otyt06_pad_invariant" : command => do
  Tamarin.proofInvariant
    (← `(command| theorem baseKnown : Tamarin.KnownEqs sig.noAC :=
      Tamarin.KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)))
    (← `(Tamarin.App.attackerPublishablePadSum (s := Tamarin.xorrSym) baseKnown pads rfl rfl
      sig_multiset sig_dh sig_xor sig_ac (by decide)))

set_option hygiene false in
elab "#otyt06_proof_kit" : command => do
  Tamarin.proofKit {
    cons := ← `(Tamarin.tuple_cons_of_free pair_free)
    inj := ← `(Tamarin.tuple_inj_of_free pair_free)
    pub := ← `(Tamarin.tuple_publishable_of_free pair_free) }

end AcOTYT06Shared

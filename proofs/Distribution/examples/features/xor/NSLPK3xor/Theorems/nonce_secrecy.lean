import Distribution.examples.features.xor.NSLPK3xor.Replay.nonce_secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSLPK3XOR.nonce_secrecy` of `examples/features/xor/NSLPK3xor.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.NSLPK3xor.nonce_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3XOR.deep _root_.NSLPK3XOR.nonce_secrecy.deep :=
  NSLPK3XOR.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.NSLPK3xor.nonce_secrecy.fails via NSLPK3XOR.Replay.refutation

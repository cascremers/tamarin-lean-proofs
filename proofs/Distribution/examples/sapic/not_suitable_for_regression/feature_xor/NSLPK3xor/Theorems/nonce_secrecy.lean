import Distribution.examples.sapic.not_suitable_for_regression.feature_xor.NSLPK3xor.Replay.nonce_secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSLPK3XOR.nonce_secrecy` of `examples/sapic/not-suitable-for-regression/feature-xor/NSLPK3xor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_xor.NSLPK3xor.nonce_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3XOR.deep _root_.NSLPK3XOR.nonce_secrecy.deep :=
  NSLPK3XOR.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_xor.NSLPK3xor.nonce_secrecy.holds via NSLPK3XOR.Replay.proof

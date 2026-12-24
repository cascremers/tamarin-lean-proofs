import Distribution.examples.sapic.not_suitable_for_regression.feature_xor.NSLPK3xor.Replay.session_key_setup_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSLPK3XOR.session_key_setup_possible` of `examples/sapic/not-suitable-for-regression/feature-xor/NSLPK3xor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_xor.NSLPK3xor.session_key_setup_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3XOR.deep _root_.NSLPK3XOR.session_key_setup_possible.deep :=
  NSLPK3XOR.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_xor.NSLPK3xor.session_key_setup_possible.holds via NSLPK3XOR.Replay.proof

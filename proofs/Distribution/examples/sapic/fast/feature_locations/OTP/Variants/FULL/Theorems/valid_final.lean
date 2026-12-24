import Distribution.examples.sapic.fast.feature_locations.OTP.Variants.FULL.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTP_feature_locations_FULL.valid_final` of `examples/sapic/fast/feature-locations/OTP+FULL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.OTP_FULL.valid_final.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTP_feature_locations_FULL.deep _root_.OTP_feature_locations_FULL.valid_final.deep :=
  OTP_feature_locations_FULL.valid_final_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.OTP_FULL.valid_final.holds via OTP_feature_locations_FULL.valid_final_proof

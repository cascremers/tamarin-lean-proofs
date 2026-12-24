import Distribution.examples.sapic.fast.feature_locations.OTP.SapicLocOTPProofs
import Distribution.examples.sapic.fast.feature_locations.OTP.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.sapic.fast.feature_locations.OTP.SapicLocOTPProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `OTP.key_ex` of `examples/sapic/fast/feature-locations/OTP.spthy` holds in Tamarin's trace semantics. -/
theorem OTP.key_ex.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV OTP.deep OTP.key_ex.deep :=
  OTP.key_ex.semantics_iff.2 OTP.KeyEx.key_ex_proof
#semantics_holds_axioms OTP.key_ex.holds via OTP.KeyEx.key_ex_proof

/-- `OTP.valid` of `examples/sapic/fast/feature-locations/OTP.spthy` holds in Tamarin's trace semantics. -/
theorem OTP.valid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV OTP.deep OTP.valid.deep :=
  OTP.valid.semantics_iff.2 OTP.Valid.valid_proof
#semantics_holds_axioms OTP.valid.holds via OTP.Valid.valid_proof

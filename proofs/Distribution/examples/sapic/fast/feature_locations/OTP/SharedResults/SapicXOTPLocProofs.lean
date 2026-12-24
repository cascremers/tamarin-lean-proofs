import Distribution.examples.sapic.fast.feature_locations.OTP.SapicXOTPLocProofs
import Distribution.examples.sapic.fast.feature_locations.OTP.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.sapic.fast.feature_locations.OTP.SapicXOTPLocProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `OTP.unic` of `examples/sapic/fast/feature-locations/OTP.spthy` holds in Tamarin's trace semantics. -/
theorem OTP.unic.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV OTP.deep OTP.unic.deep :=
  OTP.unic.semantics_iff.2 OTP.unic_proof
#semantics_holds_axioms OTP.unic.holds via OTP.unic_proof

/-- `OTP.unic_2` of `examples/sapic/fast/feature-locations/OTP.spthy` holds in Tamarin's trace semantics. -/
theorem OTP.unic_2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV OTP.deep OTP.unic_2.deep :=
  OTP.unic_2.semantics_iff.2 OTP.unic_2_proof
#semantics_holds_axioms OTP.unic_2.holds via OTP.unic_2_proof

import Distribution.examples.sapic.export.ExistingSapicModels.OTP.SapicXOTPExportProofs
import Distribution.examples.sapic.export.ExistingSapicModels.OTP.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.sapic.export.ExistingSapicModels.OTP.SapicXOTPExportProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `OTP.unic` of `examples/sapic/export/ExistingSapicModels/OTP.spthy` holds in Tamarin's trace semantics. -/
theorem OTP.unic.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV OTP.deep OTP.unic.deep :=
  OTP.unic.semantics_iff.2 OTP.unic_proof
#semantics_holds_axioms OTP.unic.holds via OTP.unic_proof

/-- `OTP.unic_2` of `examples/sapic/export/ExistingSapicModels/OTP.spthy` holds in Tamarin's trace semantics. -/
theorem OTP.unic_2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV OTP.deep OTP.unic_2.deep :=
  OTP.unic_2.semantics_iff.2 OTP.unic_2_proof
#semantics_holds_axioms OTP.unic_2.holds via OTP.unic_2_proof

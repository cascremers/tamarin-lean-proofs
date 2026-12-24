import Distribution.examples.sapic.export.ExistingSapicModels.OTP.Variants.FULL.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTP_ExistingSapicModels_FULL.valid_final` of `examples/sapic/export/ExistingSapicModels/OTP+FULL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.OTP_FULL.valid_final.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTP_ExistingSapicModels_FULL.deep _root_.OTP_ExistingSapicModels_FULL.valid_final.deep :=
  OTP_ExistingSapicModels_FULL.valid_final_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.OTP_FULL.valid_final.holds via OTP_ExistingSapicModels_FULL.valid_final_proof

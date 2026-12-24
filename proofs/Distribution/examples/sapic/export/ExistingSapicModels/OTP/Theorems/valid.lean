import Distribution.examples.sapic.export.ExistingSapicModels.OTP.SharedResults.SapicLocOTPExportProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.OTP.valid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTP.deep _root_.OTP.valid.deep :=
  _root_.OTP.valid.holds

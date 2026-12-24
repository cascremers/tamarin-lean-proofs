import Distribution.examples.sapic.export.ExistingSapicModels.OTP.SharedResults.SapicLocOTPExportProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.OTP.key_ex.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTP.deep _root_.OTP.key_ex.deep :=
  _root_.OTP.key_ex.holds

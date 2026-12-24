import Distribution.examples.sapic.fast.feature_locations.OTP.SharedResults.SapicLocOTPProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.OTP.valid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTP.deep _root_.OTP.valid.deep :=
  _root_.OTP.valid.holds

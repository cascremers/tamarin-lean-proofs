import Distribution.examples.sapic.fast.feature_locations.OTP.SharedResults.SapicLocOTPProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.OTP.key_ex.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTP.deep _root_.OTP.key_ex.deep :=
  _root_.OTP.key_ex.holds

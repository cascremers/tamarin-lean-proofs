import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.SharedResults

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.device_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTPoverSMS_EA.deep _root_.OTPoverSMS_EA.device_authentication.deep :=
  _root_.OTPoverSMS_EA.device_authentication.holds

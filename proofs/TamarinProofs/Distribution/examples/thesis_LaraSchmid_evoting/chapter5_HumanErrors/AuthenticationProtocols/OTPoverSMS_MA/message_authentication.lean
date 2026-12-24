import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_MA.Replay.message_authentication

theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_MA.message_authentication.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTPoverSMS_MA.deep _root_.OTPoverSMS_MA.message_authentication.deep :=
  _root_.OTPoverSMS_MA.message_authentication.fails

import TamarinSemanticsHolds.TamarinTests.AuthSigningProofs

theorem TamarinProofs.Distribution.manual.code.auth_signing.message_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.auth_signing.deep _root_.auth_signing.message_authentication.deep :=
  _root_.auth_signing.message_authentication.holds

import TamarinSemanticsHolds.TamarinTestsAlt2.BeyondNSLPK3ManualProofs

theorem TamarinProofs.Distribution.manual.code.NSLPK3.nonce_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3.deep _root_.NSLPK3.nonce_secrecy.deep :=
  _root_.NSLPK3.nonce_secrecy.holds

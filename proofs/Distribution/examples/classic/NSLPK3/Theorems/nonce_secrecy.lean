import Distribution.examples.classic.NSLPK3.SharedResults

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.classic.NSLPK3.nonce_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3.deep _root_.NSLPK3.nonce_secrecy.deep :=
  _root_.NSLPK3.nonce_secrecy.holds

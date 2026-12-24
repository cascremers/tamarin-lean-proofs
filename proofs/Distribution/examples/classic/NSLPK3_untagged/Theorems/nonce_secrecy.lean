import Distribution.examples.classic.NSLPK3_untagged.SharedResults

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.classic.NSLPK3_untagged.nonce_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3_untagged.deep _root_.NSLPK3_untagged.nonce_secrecy.deep :=
  _root_.NSLPK3_untagged.nonce_secrecy.holds

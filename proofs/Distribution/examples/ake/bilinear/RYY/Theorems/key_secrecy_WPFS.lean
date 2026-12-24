import Distribution.examples.ake.bilinear.RYY.SharedResults

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.ake.bilinear.RYY.key_secrecy_WPFS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RYY.deep _root_.RYY.key_secrecy_WPFS.deep :=
  _root_.RYY.key_secrecy_WPFS.holds

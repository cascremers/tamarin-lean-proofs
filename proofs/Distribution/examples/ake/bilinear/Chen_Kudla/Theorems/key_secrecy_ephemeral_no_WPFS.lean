import Distribution.examples.ake.bilinear.Chen_Kudla.SharedResults

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.ake.bilinear.Chen_Kudla.key_secrecy_ephemeral_no_WPFS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chen_Kudla.deep _root_.Chen_Kudla.key_secrecy_ephemeral_no_WPFS.deep :=
  _root_.Chen_Kudla.key_secrecy_ephemeral_no_WPFS.holds

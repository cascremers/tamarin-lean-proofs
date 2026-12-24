import Distribution.examples.csf26_ac.Shared.SharedResults.ACYubikeyMultisetDYProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.fast.Yubikey_multiset.injective_correspondance.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyMultisets.deep _root_.YubikeyMultisets.injective_correspondance.deep :=
  _root_.YubikeyMultisets.injective_correspondance.holds

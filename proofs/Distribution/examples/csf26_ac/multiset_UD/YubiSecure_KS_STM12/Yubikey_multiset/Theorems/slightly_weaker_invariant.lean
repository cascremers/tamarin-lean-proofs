import Distribution.examples.csf26_ac.Shared.SharedResults.ACYubikeyMultisetProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_multiset.slightly_weaker_invariant.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyMultisets.deep _root_.YubikeyMultisets.slightly_weaker_invariant.deep :=
  _root_.YubikeyMultisets.slightly_weaker_invariant.holds

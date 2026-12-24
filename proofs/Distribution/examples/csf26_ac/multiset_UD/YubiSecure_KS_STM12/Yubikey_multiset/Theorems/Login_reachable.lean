import Distribution.examples.csf26_ac.Shared.SharedResults.ACYubikeyMultisetReplayProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_multiset.Login_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyMultisets.deep _root_.YubikeyMultisets.Login_reachable.deep :=
  _root_.YubikeyMultisets.Login_reachable.holds

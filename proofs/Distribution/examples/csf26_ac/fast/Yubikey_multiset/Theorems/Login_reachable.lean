import Distribution.examples.csf26_ac.Shared.SharedResults.ACYubikeyMultisetReplayProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.fast.Yubikey_multiset.Login_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyMultisets.deep _root_.YubikeyMultisets.Login_reachable.deep :=
  _root_.YubikeyMultisets.Login_reachable.holds

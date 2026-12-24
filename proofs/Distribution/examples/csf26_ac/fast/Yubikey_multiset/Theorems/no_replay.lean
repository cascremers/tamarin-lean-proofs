import Distribution.examples.csf26_ac.Shared.SharedResults.ACYubikeyMultisetProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.fast.Yubikey_multiset.no_replay.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyMultisets.deep _root_.YubikeyMultisets.no_replay.deep :=
  _root_.YubikeyMultisets.no_replay.holds

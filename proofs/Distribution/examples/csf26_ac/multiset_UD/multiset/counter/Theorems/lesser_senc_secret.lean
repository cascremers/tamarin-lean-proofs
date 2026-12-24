import Distribution.examples.csf26_ac.Shared.SharedResults.ACCounterDYProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.multiset.counter.lesser_senc_secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter.deep _root_.counter.lesser_senc_secret.deep :=
  _root_.counter.lesser_senc_secret.holds

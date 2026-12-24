import Distribution.examples.csf26_ac.Shared.SharedResults.ACCounterProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.multiset.counter.counter_start.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter.deep _root_.counter.counter_start.deep :=
  _root_.counter.counter_start.holds

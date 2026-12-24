import Distribution.examples.csf26_ac.Shared.SharedResults.ACCounterProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.multiset.counter.counters_linear_order.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter.deep _root_.counter.counters_linear_order.deep :=
  _root_.counter.counters_linear_order.holds

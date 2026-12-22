import TamarinSemanticsHolds.TamarinTests.RegGuardedConnectivesProofs

theorem TamarinProofs.Distribution.examples.regression.trace.guarded_connectives.collapsed_disjunction_wrong_order.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GuardedConnectives.deep _root_.GuardedConnectives.collapsed_disjunction_wrong_order.deep :=
  _root_.GuardedConnectives.collapsed_disjunction_wrong_order.fails

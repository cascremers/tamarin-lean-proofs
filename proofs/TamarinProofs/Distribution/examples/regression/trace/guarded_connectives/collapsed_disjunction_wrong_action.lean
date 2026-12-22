import TamarinSemanticsHolds.TamarinTests.RegGuardedConnectivesProofs

theorem TamarinProofs.Distribution.examples.regression.trace.guarded_connectives.collapsed_disjunction_wrong_action.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GuardedConnectives.deep _root_.GuardedConnectives.collapsed_disjunction_wrong_action.deep :=
  _root_.GuardedConnectives.collapsed_disjunction_wrong_action.fails

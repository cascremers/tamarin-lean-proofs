import External.lb_rcppa.lbrcppa02.P2_time_period_authorization
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P2_time_period_authorization` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P2_time_period_authorization.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P2_time_period_authorization.deep :=
  LB_RCPPA.P2_time_period_authorization.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P2_time_period_authorization.holds via LB_RCPPA.P2_time_period_authorization.proof

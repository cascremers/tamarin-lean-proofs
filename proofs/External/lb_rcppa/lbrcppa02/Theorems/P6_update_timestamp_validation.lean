import External.lb_rcppa.lbrcppa02.P6_update_timestamp_validation
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P6_update_timestamp_validation` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P6_update_timestamp_validation.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P6_update_timestamp_validation.deep :=
  LB_RCPPA.P6_update_timestamp_validation.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P6_update_timestamp_validation.holds via LB_RCPPA.P6_update_timestamp_validation.proof

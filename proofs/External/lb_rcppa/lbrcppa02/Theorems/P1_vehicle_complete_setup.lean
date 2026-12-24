import External.lb_rcppa.lbrcppa02.P1_vehicle_complete_setup
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P1_vehicle_complete_setup` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P1_vehicle_complete_setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P1_vehicle_complete_setup.deep :=
  LB_RCPPA.P1_vehicle_complete_setup.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P1_vehicle_complete_setup.holds via LB_RCPPA.P1_vehicle_complete_setup.proof

import External.lb_rcppa.lbrcppa02.P2_mutual_authentication
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P2_mutual_authentication` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P2_mutual_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P2_mutual_authentication.deep :=
  LB_RCPPA.P2_mutual_authentication.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P2_mutual_authentication.holds via LB_RCPPA.P2_mutual_authentication.proof

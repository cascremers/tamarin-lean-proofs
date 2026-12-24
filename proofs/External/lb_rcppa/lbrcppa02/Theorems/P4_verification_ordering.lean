import External.lb_rcppa.lbrcppa02.P4_verification_ordering
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P4_verification_ordering` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P4_verification_ordering.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P4_verification_ordering.deep :=
  LB_RCPPA.P4_verification_ordering.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P4_verification_ordering.holds via LB_RCPPA.P4_verification_ordering.proof

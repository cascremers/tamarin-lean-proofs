import External.lb_rcppa.lbrcppa02.P4_message_reception
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P4_message_reception` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P4_message_reception.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P4_message_reception.deep :=
  LB_RCPPA.P4_message_reception.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P4_message_reception.holds via LB_RCPPA.P4_message_reception.proof

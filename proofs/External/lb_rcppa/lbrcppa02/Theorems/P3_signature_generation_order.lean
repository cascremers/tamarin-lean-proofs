import External.lb_rcppa.lbrcppa02.P3_signature_generation_order
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P3_signature_generation_order` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P3_signature_generation_order.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P3_signature_generation_order.deep :=
  LB_RCPPA.P3_signature_generation_order.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P3_signature_generation_order.holds via LB_RCPPA.P3_signature_generation_order.proof

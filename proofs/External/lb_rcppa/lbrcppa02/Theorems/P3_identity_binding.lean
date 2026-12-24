import External.lb_rcppa.lbrcppa02.P3_identity_binding
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P3_identity_binding` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P3_identity_binding.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P3_identity_binding.deep :=
  LB_RCPPA.P3_identity_binding.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P3_identity_binding.holds via LB_RCPPA.P3_identity_binding.proof

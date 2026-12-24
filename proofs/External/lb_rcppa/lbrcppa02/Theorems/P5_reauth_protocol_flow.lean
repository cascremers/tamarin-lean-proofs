import External.lb_rcppa.lbrcppa02.P5_reauth_protocol_flow
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P5_reauth_protocol_flow` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P5_reauth_protocol_flow.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P5_reauth_protocol_flow.deep :=
  LB_RCPPA.P5_reauth_protocol_flow.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P5_reauth_protocol_flow.holds via LB_RCPPA.P5_reauth_protocol_flow.proof

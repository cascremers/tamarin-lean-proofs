import External.lb_rcppa.lbrcppa02.P5_reauth_ml_consistency
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P5_reauth_ml_consistency` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P5_reauth_ml_consistency.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P5_reauth_ml_consistency.deep :=
  LB_RCPPA.P5_reauth_ml_consistency.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P5_reauth_ml_consistency.holds via LB_RCPPA.P5_reauth_ml_consistency.proof

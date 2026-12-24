import External.lb_rcppa.lbrcppa02.P5_reauth_credential_preservation
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P5_reauth_credential_preservation` of `corpus-large/lb-rcppa/lbrcppa02.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P5_reauth_credential_preservation.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P5_reauth_credential_preservation.deep :=
  LB_RCPPA.P5_reauth_credential_preservation.refutation
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P5_reauth_credential_preservation.fails via LB_RCPPA.P5_reauth_credential_preservation.refutation

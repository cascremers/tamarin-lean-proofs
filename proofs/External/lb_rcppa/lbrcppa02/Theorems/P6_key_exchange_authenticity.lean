import External.lb_rcppa.lbrcppa02.P6_key_exchange_authenticity
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LB_RCPPA.P6_key_exchange_authenticity` of `corpus-large/lb-rcppa/lbrcppa02.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.lb_rcppa.lbrcppa02.P6_key_exchange_authenticity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LB_RCPPA.deep _root_.LB_RCPPA.P6_key_exchange_authenticity.deep :=
  LB_RCPPA.P6_key_exchange_authenticity.proof
#semantics_holds_axioms TamarinProofs.Large.lb_rcppa.lbrcppa02.P6_key_exchange_authenticity.holds via LB_RCPPA.P6_key_exchange_authenticity.proof

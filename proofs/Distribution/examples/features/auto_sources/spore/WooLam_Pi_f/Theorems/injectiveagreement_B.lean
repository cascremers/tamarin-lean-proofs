import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiResponderInjectiveProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WooLamPi_f.injectiveagreement_B` of `examples/features/auto-sources/spore/WooLam_Pi_f.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.injectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WooLamPi_f.deep _root_.WooLamPi_f.injectiveagreement_B.deep :=
  WooLamPi_f.injectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.injectiveagreement_B.holds via WooLamPi_f.injectiveagreement_B_proof

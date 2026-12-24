import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiResponderAgreementProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WooLamPi_f.agreement_B` of `examples/features/auto-sources/spore/WooLam_Pi_f.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.agreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WooLamPi_f.deep _root_.WooLamPi_f.agreement_B.deep :=
  WooLamPi_f.agreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.agreement_B.holds via WooLamPi_f.agreement_B_proof

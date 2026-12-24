import Distribution.examples.features.auto_sources.spore.Nssk.NsskResponderInjectiveProofs
import Distribution.examples.features.auto_sources.spore.Nssk.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Nssk.injectiveagreement_B` of `examples/features/auto-sources/spore/Nssk.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.injectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk.deep _root_.Nssk.injectiveagreement_B.deep :=
  Nssk.injectiveagreement_B.semantics_iff.2 Nssk.injectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.injectiveagreement_B.holds via Nssk.injectiveagreement_B_proof

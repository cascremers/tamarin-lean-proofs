import Distribution.examples.features.auto_sources.spore.Nssk.NsskInitiatorInjectiveProofs
import Distribution.examples.features.auto_sources.spore.Nssk.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Nssk.injectiveagreement_A` of `examples/features/auto-sources/spore/Nssk.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.injectiveagreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk.deep _root_.Nssk.injectiveagreement_A.deep :=
  Nssk.injectiveagreement_A.semantics_iff.2 Nssk.injectiveagreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.injectiveagreement_A.holds via Nssk.injectiveagreement_A_proof

import Distribution.examples.features.auto_sources.spore.Nssk_amended.NsskAmendedInitiatorInjectiveProofs
import Distribution.examples.features.auto_sources.spore.Nssk_amended.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Nssk_amended.injectiveagreement_A` of `examples/features/auto-sources/spore/Nssk_amended.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk_amended.injectiveagreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk_amended.deep _root_.Nssk_amended.injectiveagreement_A.deep :=
  Nssk_amended.injectiveagreement_A.semantics_iff.2 Nssk_amended.injectiveagreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk_amended.injectiveagreement_A.holds via Nssk_amended.injectiveagreement_A_proof

import Distribution.examples.features.auto_sources.spore.Nssk_amended.NsskAmendedResponderInjectiveProofs
import Distribution.examples.features.auto_sources.spore.Nssk_amended.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Nssk_amended.injectiveagreement_B` of `examples/features/auto-sources/spore/Nssk_amended.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk_amended.injectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk_amended.deep _root_.Nssk_amended.injectiveagreement_B.deep :=
  Nssk_amended.injectiveagreement_B.semantics_iff.2 Nssk_amended.injectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk_amended.injectiveagreement_B.holds via Nssk_amended.injectiveagreement_B_proof

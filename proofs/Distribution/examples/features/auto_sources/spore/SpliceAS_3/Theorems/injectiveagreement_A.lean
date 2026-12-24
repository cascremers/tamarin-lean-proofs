import Distribution.examples.features.auto_sources.spore.SpliceAS_3.SpliceAS3InitiatorInjectiveProofs
import Distribution.examples.features.auto_sources.spore.SpliceAS_3.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS_3.injectiveagreement_A` of `examples/features/auto-sources/spore/SpliceAS_3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_3.injectiveagreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS_3.deep _root_.SpliceAS_3.injectiveagreement_A.deep :=
  SpliceAS_3.injectiveagreement_A.semantics_iff.2 SpliceAS_3.injectiveagreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_3.injectiveagreement_A.holds via SpliceAS_3.injectiveagreement_A_proof

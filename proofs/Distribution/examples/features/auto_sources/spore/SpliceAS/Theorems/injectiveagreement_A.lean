import Distribution.examples.features.auto_sources.spore.SpliceAS.Proofs
import Distribution.examples.features.auto_sources.spore.SpliceAS.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS.injectiveagreement_A` of `examples/features/auto-sources/spore/SpliceAS.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS.injectiveagreement_A.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS.deep _root_.SpliceAS.injectiveagreement_A.deep :=
  fun h => SpliceAS.injectiveagreement_A_refutation (SpliceAS.injectiveagreement_A.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS.injectiveagreement_A.fails via SpliceAS.injectiveagreement_A_refutation

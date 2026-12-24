import Distribution.examples.features.auto_sources.spore.SpliceAS_2.BeyondSpliceAS2AutoSrcProofs
import Distribution.examples.features.auto_sources.spore.SpliceAS_2.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS_2.injectiveagreement_A` of `examples/features/auto-sources/spore/SpliceAS_2.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_2.injectiveagreement_A.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS_2.deep _root_.SpliceAS_2.injectiveagreement_A.deep :=
  fun h => SpliceAS_2.injectiveagreement_A_refutation (SpliceAS_2.injectiveagreement_A.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_2.injectiveagreement_A.fails via SpliceAS_2.injectiveagreement_A_refutation

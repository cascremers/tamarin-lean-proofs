import Distribution.examples.features.auto_sources.spore.SpliceAS_3.BeyondSpliceAS3AutoSrcProofs
import Distribution.examples.features.auto_sources.spore.SpliceAS_3.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS_3.injectiveagreement_B` of `examples/features/auto-sources/spore/SpliceAS_3.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_3.injectiveagreement_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS_3.deep _root_.SpliceAS_3.injectiveagreement_B.deep :=
  fun h => SpliceAS_3.injectiveagreement_B_refutation (SpliceAS_3.injectiveagreement_B.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_3.injectiveagreement_B.fails via SpliceAS_3.injectiveagreement_B_refutation

import Distribution.examples.features.auto_sources.spore.SpliceAS_2.BeyondSpliceAS2AutoSrcProofs
import Distribution.examples.features.auto_sources.spore.SpliceAS_2.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS_2.Secrecy` of `examples/features/auto-sources/spore/SpliceAS_2.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_2.Secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS_2.deep _root_.SpliceAS_2.Secrecy.deep :=
  fun h => SpliceAS_2.Secrecy_refutation (SpliceAS_2.Secrecy.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_2.Secrecy.fails via SpliceAS_2.Secrecy_refutation

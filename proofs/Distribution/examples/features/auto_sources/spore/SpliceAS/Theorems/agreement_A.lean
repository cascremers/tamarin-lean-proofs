import Distribution.examples.features.auto_sources.spore.SpliceAS.Proofs
import Distribution.examples.features.auto_sources.spore.SpliceAS.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS.agreement_A` of `examples/features/auto-sources/spore/SpliceAS.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS.agreement_A.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS.deep _root_.SpliceAS.agreement_A.deep :=
  fun h => SpliceAS.agreement_A_refutation (SpliceAS.agreement_A.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS.agreement_A.fails via SpliceAS.agreement_A_refutation

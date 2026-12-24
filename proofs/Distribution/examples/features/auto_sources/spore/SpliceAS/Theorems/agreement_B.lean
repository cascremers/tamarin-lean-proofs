import Distribution.examples.features.auto_sources.spore.SpliceAS.Replay.agreement_B
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS.agreement_B` of `examples/features/auto-sources/spore/SpliceAS.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS.agreement_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS.deep _root_.SpliceAS.agreement_B.deep :=
  SpliceAS.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS.agreement_B.fails via SpliceAS.Replay.refutation

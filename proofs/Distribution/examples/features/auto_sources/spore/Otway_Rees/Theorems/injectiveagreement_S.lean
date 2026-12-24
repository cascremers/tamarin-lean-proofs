import Distribution.examples.features.auto_sources.spore.Otway_Rees.Replay.injectiveagreement_S
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Otway_Rees.injectiveagreement_S` of `examples/features/auto-sources/spore/Otway-Rees.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.injectiveagreement_S.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Otway_Rees.deep _root_.Otway_Rees.injectiveagreement_S.deep :=
  Otway_Rees.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.injectiveagreement_S.fails via Otway_Rees.Replay.refutation

import Distribution.examples.features.macros.MacroWithTacticLAK06_state.Replay.noninjectiveagreementREADER
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroWithTacticLAK06_state.noninjectiveagreementREADER` of `examples/features/macros/MacroWithTacticLAK06_state.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroWithTacticLAK06_state.noninjectiveagreementREADER.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroWithTacticLAK06_state.deep _root_.MacroWithTacticLAK06_state.noninjectiveagreementREADER.deep :=
  MacroWithTacticLAK06_state.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroWithTacticLAK06_state.noninjectiveagreementREADER.fails via MacroWithTacticLAK06_state.Replay.refutation

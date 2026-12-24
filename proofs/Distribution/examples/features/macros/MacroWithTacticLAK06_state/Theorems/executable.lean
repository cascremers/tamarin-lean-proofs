import Distribution.examples.features.macros.MacroWithTacticLAK06_state.MacroLak06StateExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroWithTacticLAK06_state.executable` of `examples/features/macros/MacroWithTacticLAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroWithTacticLAK06_state.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroWithTacticLAK06_state.deep _root_.MacroWithTacticLAK06_state.executable.deep :=
  MacroWithTacticLAK06_state.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroWithTacticLAK06_state.executable.holds via MacroWithTacticLAK06_state.Replay.executable_proof

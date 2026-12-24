import Distribution.examples.features.macros.MacroWithTacticLAK06_state.XorMacroLAK06StateProofs
import Distribution.examples.features.macros.MacroWithTacticLAK06_state.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroWithTacticLAK06_state.helpingUpdateKey` of `examples/features/macros/MacroWithTacticLAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroWithTacticLAK06_state.helpingUpdateKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroWithTacticLAK06_state.deep _root_.MacroWithTacticLAK06_state.helpingUpdateKey.deep :=
  MacroWithTacticLAK06_state.helpingUpdateKey.semantics_iff.2 MacroWithTacticLAK06_state.helpingUpdateKey_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroWithTacticLAK06_state.helpingUpdateKey.holds via MacroWithTacticLAK06_state.helpingUpdateKey_proof

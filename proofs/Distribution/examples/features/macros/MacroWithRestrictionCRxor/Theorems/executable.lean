import Distribution.examples.features.macros.MacroWithRestrictionCRxor.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroWithRestrictionCRXOR.executable` of `examples/features/macros/MacroWithRestrictionCRxor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroWithRestrictionCRxor.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroWithRestrictionCRXOR.deep _root_.MacroWithRestrictionCRXOR.executable.deep :=
  MacroWithRestrictionCRXOR.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroWithRestrictionCRxor.executable.holds via MacroWithRestrictionCRXOR.Replay.proof

import Distribution.examples.features.macros.MacroInLemmasAndRestrictions.Replay.M
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacrosInLemmasAndRestrictions.M` of `examples/features/macros/MacroInLemmasAndRestrictions.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroInLemmasAndRestrictions.M.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacrosInLemmasAndRestrictions.deep _root_.MacrosInLemmasAndRestrictions.M.deep :=
  MacrosInLemmasAndRestrictions.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroInLemmasAndRestrictions.M.holds via MacrosInLemmasAndRestrictions.Replay.proof

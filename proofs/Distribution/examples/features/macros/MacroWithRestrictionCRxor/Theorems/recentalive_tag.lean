import Distribution.examples.features.macros.MacroWithRestrictionCRxor.Replay.recentalive_tag
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroWithRestrictionCRXOR.recentalive_tag` of `examples/features/macros/MacroWithRestrictionCRxor.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroWithRestrictionCRxor.recentalive_tag.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroWithRestrictionCRXOR.deep _root_.MacroWithRestrictionCRXOR.recentalive_tag.deep :=
  MacroWithRestrictionCRXOR.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroWithRestrictionCRxor.recentalive_tag.fails via MacroWithRestrictionCRXOR.Replay.refutation

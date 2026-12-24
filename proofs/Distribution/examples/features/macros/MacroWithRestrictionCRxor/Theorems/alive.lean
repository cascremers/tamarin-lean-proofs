import Distribution.examples.features.macros.MacroWithRestrictionCRxor.Proofs
import Distribution.examples.features.macros.MacroWithRestrictionCRxor.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroWithRestrictionCRXOR.alive` of `examples/features/macros/MacroWithRestrictionCRxor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroWithRestrictionCRxor.alive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroWithRestrictionCRXOR.deep _root_.MacroWithRestrictionCRXOR.alive.deep :=
  MacroWithRestrictionCRXOR.alive.semantics_iff.2 MacroWithRestrictionCRXOR.alive_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroWithRestrictionCRxor.alive.holds via MacroWithRestrictionCRXOR.alive_proof

import Distribution.examples.features.macros.MacroGlobalVarNSPK3.Replay.session_key_setup_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroGlobalVarNSPK3.session_key_setup_possible` of `examples/features/macros/MacroGlobalVarNSPK3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroGlobalVarNSPK3.session_key_setup_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroGlobalVarNSPK3.deep _root_.MacroGlobalVarNSPK3.session_key_setup_possible.deep :=
  MacroGlobalVarNSPK3.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroGlobalVarNSPK3.session_key_setup_possible.holds via MacroGlobalVarNSPK3.Replay.proof

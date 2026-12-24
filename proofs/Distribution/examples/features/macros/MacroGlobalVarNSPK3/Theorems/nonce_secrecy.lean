import Distribution.examples.features.macros.MacroGlobalVarNSPK3.Replay.nonce_secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroGlobalVarNSPK3.nonce_secrecy` of `examples/features/macros/MacroGlobalVarNSPK3.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroGlobalVarNSPK3.nonce_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroGlobalVarNSPK3.deep _root_.MacroGlobalVarNSPK3.nonce_secrecy.deep :=
  MacroGlobalVarNSPK3.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroGlobalVarNSPK3.nonce_secrecy.fails via MacroGlobalVarNSPK3.Replay.refutation

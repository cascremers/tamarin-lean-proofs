import Distribution.examples.features.macros.MacroExample.Replay.Client_session_key_honest_setup
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroExemple.Client_session_key_honest_setup` of `examples/features/macros/MacroExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroExample.Client_session_key_honest_setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroExemple.deep _root_.MacroExemple.Client_session_key_honest_setup.deep :=
  MacroExemple.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroExample.Client_session_key_honest_setup.holds via MacroExemple.Replay.proof

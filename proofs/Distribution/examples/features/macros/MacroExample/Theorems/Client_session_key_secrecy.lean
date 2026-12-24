import Distribution.examples.features.macros.MacroExample.Proofs
import Distribution.examples.features.macros.MacroExample.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroExemple.Client_session_key_secrecy` of `examples/features/macros/MacroExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroExample.Client_session_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroExemple.deep _root_.MacroExemple.Client_session_key_secrecy.deep :=
  MacroExemple.Client_session_key_secrecy.semantics_iff.2 MacroExemple.client_session_key_secrecy
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroExample.Client_session_key_secrecy.holds via MacroExemple.client_session_key_secrecy

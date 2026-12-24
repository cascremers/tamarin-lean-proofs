import Distribution.examples.features.macros.MacroExample.Proofs
import Distribution.examples.features.macros.MacroExample.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroExemple.Client_auth_injective` of `examples/features/macros/MacroExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroExample.Client_auth_injective.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroExemple.deep _root_.MacroExemple.Client_auth_injective.deep :=
  MacroExemple.Client_auth_injective.semantics_iff.2 MacroExemple.client_auth_injective
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroExample.Client_auth_injective.holds via MacroExemple.client_auth_injective

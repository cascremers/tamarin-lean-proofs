import Distribution.examples.features.macros.MacroExample.Proofs
import Generated.Correspondence.Distribution.examples.features.macros.MacroExample.Theory
import TamarinDyLean.SemanticsHolds

/-- `MacroExemple.Client_auth` of `examples/features/macros/MacroExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroExample.Client_auth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroExemple.deep _root_.MacroExemple.Client_auth.deep :=
  MacroExemple.Client_auth.semantics_iff.2 MacroExemple.client_auth
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroExample.Client_auth.holds via MacroExemple.client_auth

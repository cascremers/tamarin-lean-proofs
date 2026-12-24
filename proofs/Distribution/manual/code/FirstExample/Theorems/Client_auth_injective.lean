import Distribution.manual.code.FirstExample.Proofs
import Distribution.manual.code.FirstExample.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `FirstExample.Client_auth_injective` of `manual/code/FirstExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.FirstExample.Client_auth_injective.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.FirstExample.deep _root_.FirstExample.Client_auth_injective.deep :=
  FirstExample.Client_auth_injective.semantics_iff.2 FirstExample.client_auth_injective
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.FirstExample.Client_auth_injective.holds via FirstExample.client_auth_injective

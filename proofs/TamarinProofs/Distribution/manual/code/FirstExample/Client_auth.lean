import Distribution.manual.code.FirstExample.Proofs
import Generated.Correspondence.Distribution.manual.code.FirstExample.Theory
import TamarinDyLean.SemanticsHolds

/-- `FirstExample.Client_auth` of `manual/code/FirstExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.FirstExample.Client_auth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.FirstExample.deep _root_.FirstExample.Client_auth.deep :=
  FirstExample.Client_auth.semantics_iff.2 FirstExample.client_auth
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.FirstExample.Client_auth.holds via FirstExample.client_auth

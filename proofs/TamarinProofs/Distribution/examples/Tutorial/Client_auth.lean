import Distribution.examples.Tutorial.Proofs
import Generated.Correspondence.Distribution.examples.Tutorial.Theory
import TamarinDyLean.SemanticsHolds

/-- `Tutorial.Client_auth` of `examples/Tutorial.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.Tutorial.Client_auth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Tutorial.deep _root_.Tutorial.Client_auth.deep :=
  Tutorial.Client_auth.semantics_iff.2 Tutorial.client_auth
#semantics_holds_axioms TamarinProofs.Distribution.examples.Tutorial.Client_auth.holds via Tutorial.client_auth

import Distribution.examples.regression.trace.issue904.Proofs
import Distribution.examples.regression.trace.issue904.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MarkerSecrecy.secret` of `examples/regression/trace/issue904.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue904.secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MarkerSecrecy.deep _root_.MarkerSecrecy.secret.deep :=
  MarkerSecrecy.secret.semantics_iff.2 MarkerSecrecy.secret_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue904.secret.holds via MarkerSecrecy.secret_proof

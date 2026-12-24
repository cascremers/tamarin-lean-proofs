import Distribution.examples.regression.trace.proof_method_exhaustion.RegProofMethodExhaustionProofs
import Distribution.examples.regression.trace.proof_method_exhaustion.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ProofMethodExhaustion.sibling` of `examples/regression/trace/proof-method-exhaustion.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion.sibling.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ProofMethodExhaustion.deep _root_.ProofMethodExhaustion.sibling.deep :=
  ProofMethodExhaustion.sibling.semantics_iff.2 ProofMethodExhaustion.sibling_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion.sibling.holds via ProofMethodExhaustion.sibling_proof

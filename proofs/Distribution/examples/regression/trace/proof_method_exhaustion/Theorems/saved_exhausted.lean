import Distribution.examples.regression.trace.proof_method_exhaustion.BeyondProofMethodExhaustionProofs
import Distribution.examples.regression.trace.proof_method_exhaustion.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ProofMethodExhaustion.saved_exhausted` of `examples/regression/trace/proof-method-exhaustion.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion.saved_exhausted.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ProofMethodExhaustion.deep _root_.ProofMethodExhaustion.saved_exhausted.deep :=
  fun h => ProofMethodExhaustion.saved_exhausted_proof (ProofMethodExhaustion.saved_exhausted.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion.saved_exhausted.fails via ProofMethodExhaustion.saved_exhausted_proof

import Distribution.examples.regression.trace.proof_method_exhaustion.BeyondProofMethodExhaustionProofs
import Distribution.examples.regression.trace.proof_method_exhaustion.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ProofMethodExhaustion.exhausted` of `examples/regression/trace/proof-method-exhaustion.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion.exhausted.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ProofMethodExhaustion.deep _root_.ProofMethodExhaustion.exhausted.deep :=
  fun h => ProofMethodExhaustion.exhausted_proof (ProofMethodExhaustion.exhausted.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion.exhausted.fails via ProofMethodExhaustion.exhausted_proof

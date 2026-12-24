import Distribution.examples.regression.trace.proof_method_exhaustion.Variants.INVALID.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ProofMethodExhaustion_INVALID.simplifiable` of `examples/regression/trace/proof-method-exhaustion+INVALID.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion_INVALID.simplifiable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ProofMethodExhaustion_INVALID.deep _root_.ProofMethodExhaustion_INVALID.simplifiable.deep :=
  ProofMethodExhaustion_INVALID.simplifiable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion_INVALID.simplifiable.holds via ProofMethodExhaustion_INVALID.simplifiable_proof

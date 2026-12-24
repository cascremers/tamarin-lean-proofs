import Distribution.examples.regression.trace.proof_method_exhaustion.Variants.INVALID.Replay.inductive
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ProofMethodExhaustion_INVALID.inductive` of `examples/regression/trace/proof-method-exhaustion+INVALID.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion_INVALID.inductive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ProofMethodExhaustion_INVALID.deep _root_.ProofMethodExhaustion_INVALID.inductive.deep :=
  ProofMethodExhaustion_INVALID.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion_INVALID.inductive.holds via ProofMethodExhaustion_INVALID.Replay.proof

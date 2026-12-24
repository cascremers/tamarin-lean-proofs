import Distribution.examples.regression.trace.proof_method_exhaustion.Variants.INVALID.Replay.open_goal
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ProofMethodExhaustion_INVALID.open_goal` of `examples/regression/trace/proof-method-exhaustion+INVALID.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion_INVALID.open_goal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ProofMethodExhaustion_INVALID.deep _root_.ProofMethodExhaustion_INVALID.open_goal.deep :=
  ProofMethodExhaustion_INVALID.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion_INVALID.open_goal.holds via ProofMethodExhaustion_INVALID.Replay.proof

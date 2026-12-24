import Distribution.examples.regression.trace.proof_method_exhaustion.Replay.handwritten
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ProofMethodExhaustion.handwritten` of `examples/regression/trace/proof-method-exhaustion.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion.handwritten.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ProofMethodExhaustion.deep _root_.ProofMethodExhaustion.handwritten.deep :=
  ProofMethodExhaustion.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion.handwritten.holds via ProofMethodExhaustion.Replay.proof

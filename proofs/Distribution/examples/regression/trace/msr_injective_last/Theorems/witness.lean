import Distribution.examples.regression.trace.msr_injective_last.Replay.witness
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `InjectiveLast.witness` of `examples/regression/trace/msr-injective-last.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.witness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InjectiveLast.deep _root_.InjectiveLast.witness.deep :=
  InjectiveLast.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.witness.holds via InjectiveLast.Replay.proof

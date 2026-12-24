import Distribution.examples.regression.trace.msr_injective_last.Replay.used_witness
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `InjectiveLast.used_witness` of `examples/regression/trace/msr-injective-last.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.used_witness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InjectiveLast.deep _root_.InjectiveLast.used_witness.deep :=
  InjectiveLast.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.used_witness.holds via InjectiveLast.Replay.proof

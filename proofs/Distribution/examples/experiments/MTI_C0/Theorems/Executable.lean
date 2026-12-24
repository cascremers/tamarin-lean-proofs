import Distribution.examples.experiments.MTI_C0.Replay.Executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MTI_C0.Executable` of `examples/experiments/MTI_C0.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.MTI_C0.Executable.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MTI_C0.deep _root_.MTI_C0.Executable.deep :=
  MTI_C0.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.MTI_C0.Executable.fails via MTI_C0.Replay.refutation

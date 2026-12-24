import External.looping_signal.Signal.OuterLoopStep
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Signal.Auto_OuterLoopStep` of `corpus-large/looping-signal/Signal.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.looping_signal.Signal.Auto_OuterLoopStep.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Signal.deep _root_.Signal.Auto_OuterLoopStep.deep :=
  Signal.Auto_OuterLoopStep.proof
#semantics_holds_axioms TamarinProofs.Large.looping_signal.Signal.Auto_OuterLoopStep.holds via Signal.Auto_OuterLoopStep.proof

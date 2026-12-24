import External.looping_signal_revealing.SignalRevealing.OuterLoopStep
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SignalRevealing.Auto_OuterLoopStep` of `corpus-large/looping-signal-revealing/SignalRevealing.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.looping_signal_revealing.SignalRevealing.Auto_OuterLoopStep.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SignalRevealing.deep _root_.SignalRevealing.Auto_OuterLoopStep.deep :=
  SignalRevealing.Auto_OuterLoopStep.proof
#semantics_holds_axioms TamarinProofs.Large.looping_signal_revealing.SignalRevealing.Auto_OuterLoopStep.holds via SignalRevealing.Auto_OuterLoopStep.proof

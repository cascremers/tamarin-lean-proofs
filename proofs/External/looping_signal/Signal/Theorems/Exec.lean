import External.looping_signal.Signal.Exec
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Signal.Exec` of `corpus-large/looping-signal/Signal.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.looping_signal.Signal.Exec.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Signal.deep _root_.Signal.Exec.deep :=
  Signal.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.looping_signal.Signal.Exec.holds via Signal.Replay.proof

import External.looping_signal_revealing.SignalRevealing.Exec
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SignalRevealing.Exec` of `corpus-large/looping-signal-revealing/SignalRevealing.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.looping_signal_revealing.SignalRevealing.Exec.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SignalRevealing.deep _root_.SignalRevealing.Exec.deep :=
  SignalRevealing.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.looping_signal_revealing.SignalRevealing.Exec.holds via SignalRevealing.Replay.proof

import External.looping_signal_revealing.SignalRevealing.Secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SignalRevealing.Auto_Secrecy` of `corpus-large/looping-signal-revealing/SignalRevealing.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.looping_signal_revealing.SignalRevealing.Auto_Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SignalRevealing.deep _root_.SignalRevealing.Auto_Secrecy.deep :=
  SignalRevealing.Auto_Secrecy.proof
#semantics_holds_axioms TamarinProofs.Large.looping_signal_revealing.SignalRevealing.Auto_Secrecy.holds via SignalRevealing.Auto_Secrecy.proof

import External.looping_signal.Signal.Secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Signal.Auto_Secrecy` of `corpus-large/looping-signal/Signal.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.looping_signal.Signal.Auto_Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Signal.deep _root_.Signal.Auto_Secrecy.deep :=
  Signal.Auto_Secrecy.proof
#semantics_holds_axioms TamarinProofs.Large.looping_signal.Signal.Auto_Secrecy.holds via Signal.Auto_Secrecy.proof

import Distribution.examples.csf12.Artificial.Replay.Characterize_Fin
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Artificial.Characterize_Fin` of `examples/csf12/Artificial.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.Artificial.Characterize_Fin.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Artificial.deep _root_.Artificial.Characterize_Fin.deep :=
  Artificial.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.Artificial.Characterize_Fin.holds via Artificial.Replay.proof

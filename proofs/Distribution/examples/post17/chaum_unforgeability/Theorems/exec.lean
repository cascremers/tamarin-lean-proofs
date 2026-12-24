import Distribution.examples.post17.chaum_unforgeability.Replay.exec
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Chaum_Unforgeability.exec` of `examples/post17/chaum_unforgeability.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.post17.chaum_unforgeability.exec.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chaum_Unforgeability.deep _root_.Chaum_Unforgeability.exec.deep :=
  Chaum_Unforgeability.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.post17.chaum_unforgeability.exec.holds via Chaum_Unforgeability.Replay.proof

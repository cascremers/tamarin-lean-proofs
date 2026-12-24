import Distribution.examples.loops.TESLA_Scheme1.Replay.authentic_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TESLA_Scheme1.authentic_reachable` of `examples/loops/TESLA_Scheme1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.TESLA_Scheme1.authentic_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TESLA_Scheme1.deep _root_.TESLA_Scheme1.authentic_reachable.deep :=
  TESLA_Scheme1.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.TESLA_Scheme1.authentic_reachable.holds via TESLA_Scheme1.Replay.proof

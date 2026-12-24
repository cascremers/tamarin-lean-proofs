import Distribution.examples.csf20_disputeResolution.PR7_SmHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR7_SmHh.functional` of `examples/csf20-disputeResolution/PR7_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR7_SmHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR7_SmHh.deep _root_.PR7_SmHh.functional.deep :=
  PR7_SmHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR7_SmHh.functional.holds via PR7_SmHh.Replay.proof

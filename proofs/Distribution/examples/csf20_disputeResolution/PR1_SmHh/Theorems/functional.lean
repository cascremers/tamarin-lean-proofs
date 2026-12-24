import Distribution.examples.csf20_disputeResolution.PR1_SmHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR1_SmHh.functional` of `examples/csf20-disputeResolution/PR1_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR1_SmHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR1_SmHh.deep _root_.PR1_SmHh.functional.deep :=
  PR1_SmHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR1_SmHh.functional.holds via PR1_SmHh.Replay.proof

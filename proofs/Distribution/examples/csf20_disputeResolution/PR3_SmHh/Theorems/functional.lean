import Distribution.examples.csf20_disputeResolution.PR3_SmHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR3_SmHh.functional` of `examples/csf20-disputeResolution/PR3_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR3_SmHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR3_SmHh.deep _root_.PR3_SmHh.functional.deep :=
  PR3_SmHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR3_SmHh.functional.holds via PR3_SmHh.Replay.proof

import Distribution.examples.csf20_disputeResolution.PR4_SmHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR4_SmHh.functional` of `examples/csf20-disputeResolution/PR4_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_SmHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR4_SmHh.deep _root_.PR4_SmHh.functional.deep :=
  PR4_SmHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_SmHh.functional.holds via PR4_SmHh.Replay.proof

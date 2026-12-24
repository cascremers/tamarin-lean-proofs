import Distribution.examples.csf20_disputeResolution.PR5_SmHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR5_SmHh.functional` of `examples/csf20-disputeResolution/PR5_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR5_SmHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR5_SmHh.deep _root_.PR5_SmHh.functional.deep :=
  PR5_SmHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR5_SmHh.functional.holds via PR5_SmHh.Replay.proof

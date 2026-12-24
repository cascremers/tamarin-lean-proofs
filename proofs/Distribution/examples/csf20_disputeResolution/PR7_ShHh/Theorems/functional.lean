import Distribution.examples.csf20_disputeResolution.PR7_ShHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR7_ShHh.functional` of `examples/csf20-disputeResolution/PR7_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR7_ShHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR7_ShHh.deep _root_.PR7_ShHh.functional.deep :=
  PR7_ShHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR7_ShHh.functional.holds via PR7_ShHh.Replay.proof

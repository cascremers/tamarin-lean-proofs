import Distribution.examples.csf20_disputeResolution.PR4_ShHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR4_ShHh.functional` of `examples/csf20-disputeResolution/PR4_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_ShHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR4_ShHh.deep _root_.PR4_ShHh.functional.deep :=
  PR4_ShHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_ShHh.functional.holds via PR4_ShHh.Replay.proof

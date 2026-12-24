import Distribution.examples.csf20_disputeResolution.PR6_ShHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR6_ShHh.functional` of `examples/csf20-disputeResolution/PR6_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR6_ShHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR6_ShHh.deep _root_.PR6_ShHh.functional.deep :=
  PR6_ShHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR6_ShHh.functional.holds via PR6_ShHh.Replay.proof

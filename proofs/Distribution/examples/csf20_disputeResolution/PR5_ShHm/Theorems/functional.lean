import Distribution.examples.csf20_disputeResolution.PR5_ShHm.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR5_ShHm.functional` of `examples/csf20-disputeResolution/PR5_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR5_ShHm.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR5_ShHm.deep _root_.PR5_ShHm.functional.deep :=
  PR5_ShHm.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR5_ShHm.functional.holds via PR5_ShHm.Replay.proof

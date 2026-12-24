import Distribution.examples.csf20_disputeResolution.PR1_ShHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR1_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR1_ShHh.TimelyP` of `examples/csf20-disputeResolution/PR1_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR1_ShHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR1_ShHh.deep _root_.PR1_ShHh.TimelyP.deep :=
  PR1_ShHh.TimelyP.semantics_iff.2 PR1_ShHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR1_ShHh.TimelyP.holds via PR1_ShHh.TimelyP_proof

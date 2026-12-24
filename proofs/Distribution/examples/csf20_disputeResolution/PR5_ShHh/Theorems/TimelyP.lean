import Distribution.examples.csf20_disputeResolution.PR5_ShHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR5_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR5_ShHh.TimelyP` of `examples/csf20-disputeResolution/PR5_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR5_ShHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR5_ShHh.deep _root_.PR5_ShHh.TimelyP.deep :=
  PR5_ShHh.TimelyP.semantics_iff.2 PR5_ShHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR5_ShHh.TimelyP.holds via PR5_ShHh.TimelyP_proof

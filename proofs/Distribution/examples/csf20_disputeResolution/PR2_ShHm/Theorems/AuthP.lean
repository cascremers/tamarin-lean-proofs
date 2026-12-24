import Distribution.examples.csf20_disputeResolution.PR2_ShHm.Proofs
import Distribution.examples.csf20_disputeResolution.PR2_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR2_ShHm.AuthP` of `examples/csf20-disputeResolution/PR2_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR2_ShHm.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR2_ShHm.deep _root_.PR2_ShHm.AuthP.deep :=
  PR2_ShHm.AuthP.semantics_iff.2 PR2_ShHm.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR2_ShHm.AuthP.holds via PR2_ShHm.AuthP_proof

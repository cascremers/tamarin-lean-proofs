import Distribution.examples.csf20_disputeResolution.PR3_ShHm.Proofs
import Distribution.examples.csf20_disputeResolution.PR3_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR3_ShHm.AuthP` of `examples/csf20-disputeResolution/PR3_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR3_ShHm.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR3_ShHm.deep _root_.PR3_ShHm.AuthP.deep :=
  PR3_ShHm.AuthP.semantics_iff.2 PR3_ShHm.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR3_ShHm.AuthP.holds via PR3_ShHm.AuthP_proof

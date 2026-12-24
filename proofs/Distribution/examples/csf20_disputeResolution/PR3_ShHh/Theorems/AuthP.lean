import Distribution.examples.csf20_disputeResolution.PR3_ShHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR3_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR3_ShHh.AuthP` of `examples/csf20-disputeResolution/PR3_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR3_ShHh.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR3_ShHh.deep _root_.PR3_ShHh.AuthP.deep :=
  PR3_ShHh.AuthP.semantics_iff.2 PR3_ShHh.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR3_ShHh.AuthP.holds via PR3_ShHh.AuthP_proof

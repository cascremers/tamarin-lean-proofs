import Distribution.examples.csf20_disputeResolution.PR2_ShHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR2_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR2_ShHh.AuthP` of `examples/csf20-disputeResolution/PR2_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR2_ShHh.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR2_ShHh.deep _root_.PR2_ShHh.AuthP.deep :=
  PR2_ShHh.AuthP.semantics_iff.2 PR2_ShHh.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR2_ShHh.AuthP.holds via PR2_ShHh.AuthP_proof

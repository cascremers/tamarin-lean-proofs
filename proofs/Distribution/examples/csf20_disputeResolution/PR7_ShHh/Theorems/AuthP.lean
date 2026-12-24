import Distribution.examples.csf20_disputeResolution.PR7_ShHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR7_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR7_ShHh.AuthP` of `examples/csf20-disputeResolution/PR7_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR7_ShHh.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR7_ShHh.deep _root_.PR7_ShHh.AuthP.deep :=
  PR7_ShHh.AuthP.semantics_iff.2 PR7_ShHh.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR7_ShHh.AuthP.holds via PR7_ShHh.AuthP_proof

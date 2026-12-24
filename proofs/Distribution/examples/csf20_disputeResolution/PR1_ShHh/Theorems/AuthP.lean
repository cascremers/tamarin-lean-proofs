import Distribution.examples.csf20_disputeResolution.PR1_ShHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR1_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR1_ShHh.AuthP` of `examples/csf20-disputeResolution/PR1_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR1_ShHh.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR1_ShHh.deep _root_.PR1_ShHh.AuthP.deep :=
  PR1_ShHh.AuthP.semantics_iff.2 PR1_ShHh.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR1_ShHh.AuthP.holds via PR1_ShHh.AuthP_proof

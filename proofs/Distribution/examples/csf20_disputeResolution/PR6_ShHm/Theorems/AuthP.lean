import Distribution.examples.csf20_disputeResolution.PR6_ShHm.Proofs
import Distribution.examples.csf20_disputeResolution.PR6_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR6_ShHm.AuthP` of `examples/csf20-disputeResolution/PR6_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR6_ShHm.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR6_ShHm.deep _root_.PR6_ShHm.AuthP.deep :=
  PR6_ShHm.AuthP.semantics_iff.2 PR6_ShHm.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR6_ShHm.AuthP.holds via PR6_ShHm.AuthP_proof

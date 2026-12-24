import Distribution.examples.csf20_disputeResolution.PR6_ShHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR6_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR6_ShHh.AuthP` of `examples/csf20-disputeResolution/PR6_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR6_ShHh.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR6_ShHh.deep _root_.PR6_ShHh.AuthP.deep :=
  PR6_ShHh.AuthP.semantics_iff.2 PR6_ShHh.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR6_ShHh.AuthP.holds via PR6_ShHh.AuthP_proof

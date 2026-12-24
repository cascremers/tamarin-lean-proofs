import Distribution.examples.csf20_disputeResolution.PR5_ShHm.Proofs
import Distribution.examples.csf20_disputeResolution.PR5_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR5_ShHm.AuthP` of `examples/csf20-disputeResolution/PR5_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR5_ShHm.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR5_ShHm.deep _root_.PR5_ShHm.AuthP.deep :=
  PR5_ShHm.AuthP.semantics_iff.2 PR5_ShHm.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR5_ShHm.AuthP.holds via PR5_ShHm.AuthP_proof

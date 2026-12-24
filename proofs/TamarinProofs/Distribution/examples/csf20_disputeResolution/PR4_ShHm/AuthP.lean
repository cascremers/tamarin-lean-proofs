import Distribution.examples.csf20_disputeResolution.PR4_ShHm.Proofs
import Generated.Correspondence.Distribution.examples.csf20_disputeResolution.PR4_ShHm.Theory
import TamarinDyLean.SemanticsHolds

/-- `PR4_ShHm.AuthP` of `examples/csf20-disputeResolution/PR4_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_ShHm.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR4_ShHm.deep _root_.PR4_ShHm.AuthP.deep :=
  PR4_ShHm.AuthP.semantics_iff.2 PR4_ShHm.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_ShHm.AuthP.holds via PR4_ShHm.AuthP_proof

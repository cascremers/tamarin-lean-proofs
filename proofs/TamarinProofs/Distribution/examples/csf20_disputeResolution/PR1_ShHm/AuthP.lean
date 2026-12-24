import Distribution.examples.csf20_disputeResolution.PR1_ShHm.Proofs
import Generated.Correspondence.Distribution.examples.csf20_disputeResolution.PR1_ShHm.Theory
import TamarinDyLean.SemanticsHolds

/-- `PR1_ShHm.AuthP` of `examples/csf20-disputeResolution/PR1_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR1_ShHm.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR1_ShHm.deep _root_.PR1_ShHm.AuthP.deep :=
  PR1_ShHm.AuthP.semantics_iff.2 PR1_ShHm.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR1_ShHm.AuthP.holds via PR1_ShHm.AuthP_proof

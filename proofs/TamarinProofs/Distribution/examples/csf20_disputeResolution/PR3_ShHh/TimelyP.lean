import Distribution.examples.csf20_disputeResolution.PR3_ShHh.Proofs
import Generated.Correspondence.Distribution.examples.csf20_disputeResolution.PR3_ShHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `PR3_ShHh.TimelyP` of `examples/csf20-disputeResolution/PR3_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR3_ShHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR3_ShHh.deep _root_.PR3_ShHh.TimelyP.deep :=
  PR3_ShHh.TimelyP.semantics_iff.2 PR3_ShHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR3_ShHh.TimelyP.holds via PR3_ShHh.TimelyP_proof

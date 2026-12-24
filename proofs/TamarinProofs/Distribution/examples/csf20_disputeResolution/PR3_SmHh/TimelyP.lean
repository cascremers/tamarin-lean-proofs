import Distribution.examples.csf20_disputeResolution.PR3_SmHh.Proofs
import Generated.Correspondence.Distribution.examples.csf20_disputeResolution.PR3_SmHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `PR3_SmHh.TimelyP` of `examples/csf20-disputeResolution/PR3_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR3_SmHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR3_SmHh.deep _root_.PR3_SmHh.TimelyP.deep :=
  PR3_SmHh.TimelyP.semantics_iff.2 PR3_SmHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR3_SmHh.TimelyP.holds via PR3_SmHh.TimelyP_proof

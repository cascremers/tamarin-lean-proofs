import Distribution.examples.csf20_disputeResolution.PR2_SmHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR2_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR2_SmHh.TimelyP` of `examples/csf20-disputeResolution/PR2_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR2_SmHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR2_SmHh.deep _root_.PR2_SmHh.TimelyP.deep :=
  PR2_SmHh.TimelyP.semantics_iff.2 PR2_SmHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR2_SmHh.TimelyP.holds via PR2_SmHh.TimelyP_proof

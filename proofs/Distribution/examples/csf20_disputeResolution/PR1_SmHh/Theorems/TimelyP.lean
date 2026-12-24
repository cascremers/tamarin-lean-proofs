import Distribution.examples.csf20_disputeResolution.PR1_SmHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR1_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR1_SmHh.TimelyP` of `examples/csf20-disputeResolution/PR1_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR1_SmHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR1_SmHh.deep _root_.PR1_SmHh.TimelyP.deep :=
  PR1_SmHh.TimelyP.semantics_iff.2 PR1_SmHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR1_SmHh.TimelyP.holds via PR1_SmHh.TimelyP_proof

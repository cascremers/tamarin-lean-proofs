import Distribution.examples.csf20_disputeResolution.PR7_SmHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR7_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR7_SmHh.TimelyP` of `examples/csf20-disputeResolution/PR7_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR7_SmHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR7_SmHh.deep _root_.PR7_SmHh.TimelyP.deep :=
  PR7_SmHh.TimelyP.semantics_iff.2 PR7_SmHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR7_SmHh.TimelyP.holds via PR7_SmHh.TimelyP_proof

import Distribution.examples.csf20_disputeResolution.PR4_SmHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR4_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR4_SmHh.TimelyP` of `examples/csf20-disputeResolution/PR4_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_SmHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR4_SmHh.deep _root_.PR4_SmHh.TimelyP.deep :=
  PR4_SmHh.TimelyP.semantics_iff.2 PR4_SmHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_SmHh.TimelyP.holds via PR4_SmHh.TimelyP_proof

import Distribution.examples.csf20_disputeResolution.PR6_SmHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR6_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR6_SmHh.TimelyP` of `examples/csf20-disputeResolution/PR6_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR6_SmHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR6_SmHh.deep _root_.PR6_SmHh.TimelyP.deep :=
  PR6_SmHh.TimelyP.semantics_iff.2 PR6_SmHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR6_SmHh.TimelyP.holds via PR6_SmHh.TimelyP_proof

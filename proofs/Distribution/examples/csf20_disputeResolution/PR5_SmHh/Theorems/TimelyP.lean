import Distribution.examples.csf20_disputeResolution.PR5_SmHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR5_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR5_SmHh.TimelyP` of `examples/csf20-disputeResolution/PR5_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR5_SmHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR5_SmHh.deep _root_.PR5_SmHh.TimelyP.deep :=
  PR5_SmHh.TimelyP.semantics_iff.2 PR5_SmHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR5_SmHh.TimelyP.holds via PR5_SmHh.TimelyP_proof

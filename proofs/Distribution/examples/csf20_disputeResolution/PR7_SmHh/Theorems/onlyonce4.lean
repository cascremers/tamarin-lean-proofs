import Distribution.examples.csf20_disputeResolution.PR7_SmHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR7_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR7_SmHh.onlyonce4` of `examples/csf20-disputeResolution/PR7_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR7_SmHh.onlyonce4.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR7_SmHh.deep _root_.PR7_SmHh.onlyonce4.deep :=
  PR7_SmHh.onlyonce4.semantics_iff.2 PR7_SmHh.onlyonce4_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR7_SmHh.onlyonce4.holds via PR7_SmHh.onlyonce4_proof

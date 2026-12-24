import Distribution.examples.csf20_disputeResolution.PR4_SmHh.Proofs
import Generated.Correspondence.Distribution.examples.csf20_disputeResolution.PR4_SmHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `PR4_SmHh.onlyonce1` of `examples/csf20-disputeResolution/PR4_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_SmHh.onlyonce1.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR4_SmHh.deep _root_.PR4_SmHh.onlyonce1.deep :=
  PR4_SmHh.onlyonce1.semantics_iff.2 PR4_SmHh.onlyonce1_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_SmHh.onlyonce1.holds via PR4_SmHh.onlyonce1_proof

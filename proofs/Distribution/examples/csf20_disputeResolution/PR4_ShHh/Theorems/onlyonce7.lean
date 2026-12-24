import Distribution.examples.csf20_disputeResolution.PR4_ShHh.Proofs
import Distribution.examples.csf20_disputeResolution.PR4_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR4_ShHh.onlyonce7` of `examples/csf20-disputeResolution/PR4_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_ShHh.onlyonce7.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR4_ShHh.deep _root_.PR4_ShHh.onlyonce7.deep :=
  PR4_ShHh.onlyonce7.semantics_iff.2 PR4_ShHh.onlyonce7_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.PR4_ShHh.onlyonce7.holds via PR4_ShHh.onlyonce7_proof

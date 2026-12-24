import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHm.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR4_ShHm.onlyonce4` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR4_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHm.onlyonce4.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR4_ShHm.deep _root_.PR4_ShHm.onlyonce4.deep :=
  PR4_ShHm.onlyonce4.semantics_iff.2 PR4_ShHm.onlyonce4_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHm.onlyonce4.holds via PR4_ShHm.onlyonce4_proof

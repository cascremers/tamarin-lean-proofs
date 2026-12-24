import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHh.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR4_ShHh.onlyonce4` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR4_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHh.onlyonce4.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR4_ShHh.deep _root_.PR4_ShHh.onlyonce4.deep :=
  PR4_ShHh.onlyonce4.semantics_iff.2 PR4_ShHh.onlyonce4_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHh.onlyonce4.holds via PR4_ShHh.onlyonce4_proof

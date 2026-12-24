import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHm.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR7_ShHm.onlyonce5` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR7_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHm.onlyonce5.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR7_ShHm.deep _root_.PR7_ShHm.onlyonce5.deep :=
  PR7_ShHm.onlyonce5.semantics_iff.2 PR7_ShHm.onlyonce5_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHm.onlyonce5.holds via PR7_ShHm.onlyonce5_proof

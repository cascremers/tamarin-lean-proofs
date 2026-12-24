import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR1_ShHh.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR1_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR1_ShHh.DRvoterT` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR1_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR1_ShHh.DRvoterT.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR1_ShHh.deep _root_.PR1_ShHh.DRvoterT.deep :=
  PR1_ShHh.DRvoterT.semantics_iff.2 PR1_ShHh.DRvoterT_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR1_ShHh.DRvoterT.holds via PR1_ShHh.DRvoterT_proof

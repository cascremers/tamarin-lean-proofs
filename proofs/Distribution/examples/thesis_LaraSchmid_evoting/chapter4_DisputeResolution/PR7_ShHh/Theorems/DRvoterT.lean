import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHh.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR7_ShHh.DRvoterT` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR7_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHh.DRvoterT.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR7_ShHh.deep _root_.PR7_ShHh.DRvoterT.deep :=
  PR7_ShHh.DRvoterT.semantics_iff.2 PR7_ShHh.DRvoterT_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHh.DRvoterT.holds via PR7_ShHh.DRvoterT_proof

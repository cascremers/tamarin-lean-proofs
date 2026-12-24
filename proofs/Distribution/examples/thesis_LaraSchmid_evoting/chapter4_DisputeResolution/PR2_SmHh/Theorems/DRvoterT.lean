import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_SmHh.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR2_SmHh.DRvoterT` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR2_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_SmHh.DRvoterT.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR2_SmHh.deep _root_.PR2_SmHh.DRvoterT.deep :=
  PR2_SmHh.DRvoterT.semantics_iff.2 PR2_SmHh.DRvoterT_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_SmHh.DRvoterT.holds via PR2_SmHh.DRvoterT_proof

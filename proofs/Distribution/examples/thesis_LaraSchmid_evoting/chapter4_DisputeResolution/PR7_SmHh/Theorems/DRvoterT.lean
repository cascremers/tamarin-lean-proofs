import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_SmHh.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR7_SmHh.DRvoterT` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR7_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_SmHh.DRvoterT.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR7_SmHh.deep _root_.PR7_SmHh.DRvoterT.deep :=
  PR7_SmHh.DRvoterT.semantics_iff.2 PR7_SmHh.DRvoterT_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_SmHh.DRvoterT.holds via PR7_SmHh.DRvoterT_proof

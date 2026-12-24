import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.ThAletheaDRShHhTallProofs
import Generated.Correspondence.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `aletheaDR_ShHh.DRvoterC` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.DRvoterC.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaDR_ShHh.deep _root_.aletheaDR_ShHh.DRvoterC.deep :=
  aletheaDR_ShHh.DRvoterC.semantics_iff.2 aletheaDR_ShHh.DRvoterC_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.DRvoterC.holds via aletheaDR_ShHh.DRvoterC_proof

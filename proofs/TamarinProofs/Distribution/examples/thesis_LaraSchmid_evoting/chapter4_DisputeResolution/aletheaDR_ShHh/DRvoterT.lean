import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.ThAletheaDRShHhTallProofs
import Generated.Correspondence.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `aletheaDR_ShHh.DRvoterT` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.DRvoterT.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaDR_ShHh.deep _root_.aletheaDR_ShHh.DRvoterT.deep :=
  aletheaDR_ShHh.DRvoterT.semantics_iff.2 aletheaDR_ShHh.DRvoterT_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.DRvoterT.holds via aletheaDR_ShHh.DRvoterT_proof

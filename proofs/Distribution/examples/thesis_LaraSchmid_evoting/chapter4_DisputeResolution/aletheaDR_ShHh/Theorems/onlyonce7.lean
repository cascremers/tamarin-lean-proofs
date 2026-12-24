import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.ThAletheaDRShHhProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaDR_ShHh.onlyonce7` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.onlyonce7.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaDR_ShHh.deep _root_.aletheaDR_ShHh.onlyonce7.deep :=
  aletheaDR_ShHh.onlyonce7.semantics_iff.2 aletheaDR_ShHh.onlyonce7_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.onlyonce7.holds via aletheaDR_ShHh.onlyonce7_proof

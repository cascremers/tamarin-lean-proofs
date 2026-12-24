import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.ThAletheaDRSmHhProofs
import Generated.Correspondence.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `aletheaDR_SmHh.onlyonce8` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.onlyonce8.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaDR_SmHh.deep _root_.aletheaDR_SmHh.onlyonce8.deep :=
  aletheaDR_SmHh.onlyonce8.semantics_iff.2 aletheaDR_SmHh.onlyonce8_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.onlyonce8.holds via aletheaDR_SmHh.onlyonce8_proof

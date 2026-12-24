import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.ThAletheaDRSmHhVoterProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaDR_SmHh.DRvoterT` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.DRvoterT.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaDR_SmHh.deep _root_.aletheaDR_SmHh.DRvoterT.deep :=
  aletheaDR_SmHh.DRvoterT.semantics_iff.2 aletheaDR_SmHh.DRvoterT_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.DRvoterT.holds via aletheaDR_SmHh.DRvoterT_proof

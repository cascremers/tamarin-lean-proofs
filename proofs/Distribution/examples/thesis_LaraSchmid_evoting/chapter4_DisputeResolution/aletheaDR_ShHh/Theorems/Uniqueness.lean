import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.ThAletheaDRShHhBallotProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaDR_ShHh.Uniqueness` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaDR_ShHh.deep _root_.aletheaDR_ShHh.Uniqueness.deep :=
  aletheaDR_ShHh.Uniqueness.semantics_iff.2 aletheaDR_ShHh.Uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.Uniqueness.holds via aletheaDR_ShHh.Uniqueness_proof

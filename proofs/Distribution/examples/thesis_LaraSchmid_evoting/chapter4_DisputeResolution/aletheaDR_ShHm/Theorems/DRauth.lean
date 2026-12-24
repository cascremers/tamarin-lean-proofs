import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.ThAletheaDRShHmAuthProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaDR_ShHm.DRauth` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.DRauth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaDR_ShHm.deep _root_.aletheaDR_ShHm.DRauth.deep :=
  aletheaDR_ShHm.DRauth.semantics_iff.2 aletheaDR_ShHm.DRauth_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.DRauth.holds via aletheaDR_ShHm.DRauth_proof

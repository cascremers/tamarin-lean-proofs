import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaDR_ShHm.functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaDR_ShHm.deep _root_.aletheaDR_ShHm.functional.deep :=
  aletheaDR_ShHm.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.functional.holds via aletheaDR_ShHm.Replay.proof

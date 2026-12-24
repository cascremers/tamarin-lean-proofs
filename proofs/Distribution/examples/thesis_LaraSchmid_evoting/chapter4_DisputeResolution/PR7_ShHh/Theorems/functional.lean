import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR7_ShHh.functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR7_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR7_ShHh.deep _root_.PR7_ShHh.functional.deep :=
  PR7_ShHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR7_ShHh.functional.holds via PR7_ShHh.Replay.proof

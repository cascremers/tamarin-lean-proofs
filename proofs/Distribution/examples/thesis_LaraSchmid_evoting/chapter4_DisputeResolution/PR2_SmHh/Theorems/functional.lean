import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_SmHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR2_SmHh.functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR2_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_SmHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR2_SmHh.deep _root_.PR2_SmHh.functional.deep :=
  PR2_SmHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_SmHh.functional.holds via PR2_SmHh.Replay.proof

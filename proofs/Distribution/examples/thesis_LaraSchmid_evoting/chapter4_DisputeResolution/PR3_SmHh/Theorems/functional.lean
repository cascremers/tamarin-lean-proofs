import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_SmHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR3_SmHh.functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR3_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_SmHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR3_SmHh.deep _root_.PR3_SmHh.functional.deep :=
  PR3_SmHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_SmHh.functional.holds via PR3_SmHh.Replay.proof

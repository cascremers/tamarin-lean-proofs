import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_ShHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR3_ShHh.functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR3_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_ShHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR3_ShHh.deep _root_.PR3_ShHh.functional.deep :=
  PR3_ShHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_ShHh.functional.holds via PR3_ShHh.Replay.proof

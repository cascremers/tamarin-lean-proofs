import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_ShHm.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR3_ShHm.functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR3_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_ShHm.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR3_ShHm.deep _root_.PR3_ShHm.functional.deep :=
  PR3_ShHm.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_ShHm.functional.holds via PR3_ShHm.Replay.proof

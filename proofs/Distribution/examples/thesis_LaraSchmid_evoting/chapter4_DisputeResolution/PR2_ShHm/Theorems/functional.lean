import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_ShHm.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR2_ShHm.functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR2_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_ShHm.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR2_ShHm.deep _root_.PR2_ShHm.functional.deep :=
  PR2_ShHm.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_ShHm.functional.holds via PR2_ShHm.Replay.proof

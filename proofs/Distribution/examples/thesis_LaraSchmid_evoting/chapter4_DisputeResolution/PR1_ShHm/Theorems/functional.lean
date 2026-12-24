import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR1_ShHm.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR1_ShHm.functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR1_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR1_ShHm.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR1_ShHm.deep _root_.PR1_ShHm.functional.deep :=
  PR1_ShHm.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR1_ShHm.functional.holds via PR1_ShHm.Replay.proof

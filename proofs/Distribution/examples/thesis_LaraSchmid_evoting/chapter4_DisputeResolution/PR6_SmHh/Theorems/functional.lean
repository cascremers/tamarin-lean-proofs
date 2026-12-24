import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR6_SmHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR6_SmHh.functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR6_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR6_SmHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR6_SmHh.deep _root_.PR6_SmHh.functional.deep :=
  PR6_SmHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR6_SmHh.functional.holds via PR6_SmHh.Replay.proof

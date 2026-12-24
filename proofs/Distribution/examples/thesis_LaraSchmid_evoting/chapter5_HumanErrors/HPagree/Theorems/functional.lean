import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `HPagree.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/HPagree.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.HPagree.deep _root_.HPagree.functional.deep :=
  HPagree.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.functional.holds via HPagree.Replay.proof

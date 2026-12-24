import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Variants.infallible.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `HPagree_infallible.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/HPagree+infallible.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree_infallible.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.HPagree_infallible.deep _root_.HPagree_infallible.functional.deep :=
  HPagree_infallible.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree_infallible.functional.holds via HPagree_infallible.Replay.proof

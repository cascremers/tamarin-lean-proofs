import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Variants.ruleBased.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `HPagree_ruleBased.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/HPagree+ruleBased.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree_ruleBased.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.HPagree_ruleBased.deep _root_.HPagree_ruleBased.functional.deep :=
  HPagree_ruleBased.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree_ruleBased.functional.holds via HPagree_ruleBased.Replay.proof

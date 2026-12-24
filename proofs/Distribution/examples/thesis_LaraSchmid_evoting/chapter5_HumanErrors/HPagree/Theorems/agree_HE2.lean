import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Replay.agree_HE2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `HPagree.agree_HE2` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/HPagree.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.agree_HE2.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.HPagree.deep _root_.HPagree.agree_HE2.deep :=
  HPagree.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.agree_HE2.fails via HPagree.Replay.refutation

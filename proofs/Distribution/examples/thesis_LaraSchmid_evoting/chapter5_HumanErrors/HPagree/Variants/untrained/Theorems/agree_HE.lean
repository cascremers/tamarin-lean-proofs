import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Variants.untrained.Replay.agree_HE
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `HPagree_untrained.agree_HE` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/HPagree+untrained.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree_untrained.agree_HE.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.HPagree_untrained.deep _root_.HPagree_untrained.agree_HE.deep :=
  HPagree_untrained.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree_untrained.agree_HE.fails via HPagree_untrained.Replay.refutation

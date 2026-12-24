import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Variants.ruleBased.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `HPagree_ruleBased.agree_HE2` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/HPagree+ruleBased.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree_ruleBased.agree_HE2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.HPagree_ruleBased.deep _root_.HPagree_ruleBased.agree_HE2.deep :=
  HPagree_ruleBased.agree_HE2_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree_ruleBased.agree_HE2.holds via HPagree_ruleBased.agree_HE2_proof

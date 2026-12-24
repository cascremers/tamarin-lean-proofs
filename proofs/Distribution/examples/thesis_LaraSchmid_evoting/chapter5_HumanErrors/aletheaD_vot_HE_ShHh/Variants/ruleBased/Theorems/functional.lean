import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Variants.ruleBased.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_vot_HE_ShHh_ruleBased.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh+ruleBased.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh_ruleBased.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_vot_HE_ShHh_ruleBased.deep _root_.aletheaD_vot_HE_ShHh_ruleBased.functional.deep :=
  aletheaD_vot_HE_ShHh_ruleBased.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh_ruleBased.functional.holds via aletheaD_vot_HE_ShHh_ruleBased.Replay.proof

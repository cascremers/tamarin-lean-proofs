import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Variants.ruleBased.Replay.indivVerif_HE
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_vot_HE_ShHh_ruleBased.indivVerif_HE` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh+ruleBased.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh_ruleBased.indivVerif_HE.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_vot_HE_ShHh_ruleBased.deep _root_.aletheaD_vot_HE_ShHh_ruleBased.indivVerif_HE.deep :=
  aletheaD_vot_HE_ShHh_ruleBased.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh_ruleBased.indivVerif_HE.fails via aletheaD_vot_HE_ShHh_ruleBased.Replay.refutation

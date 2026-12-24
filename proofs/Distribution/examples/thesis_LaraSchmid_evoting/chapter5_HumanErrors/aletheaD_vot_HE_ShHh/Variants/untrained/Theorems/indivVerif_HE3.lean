import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Variants.untrained.Replay.indivVerif_HE3
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_vot_HE_ShHh_untrained.indivVerif_HE3` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh+untrained.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh_untrained.indivVerif_HE3.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_vot_HE_ShHh_untrained.deep _root_.aletheaD_vot_HE_ShHh_untrained.indivVerif_HE3.deep :=
  aletheaD_vot_HE_ShHh_untrained.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh_untrained.indivVerif_HE3.fails via aletheaD_vot_HE_ShHh_untrained.Replay.refutation

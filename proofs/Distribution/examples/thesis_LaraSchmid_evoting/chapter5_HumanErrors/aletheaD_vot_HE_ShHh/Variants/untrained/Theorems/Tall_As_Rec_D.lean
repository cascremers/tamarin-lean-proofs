import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Variants.untrained.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_vot_HE_ShHh_untrained.Tall_As_Rec_D` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh+untrained.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh_untrained.Tall_As_Rec_D.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_vot_HE_ShHh_untrained.deep _root_.aletheaD_vot_HE_ShHh_untrained.Tall_As_Rec_D.deep :=
  aletheaD_vot_HE_ShHh_untrained.Tall_As_Rec_D_of_file
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh_untrained.Tall_As_Rec_D.holds via aletheaD_vot_HE_ShHh_untrained.Tall_As_Rec_D_of_file

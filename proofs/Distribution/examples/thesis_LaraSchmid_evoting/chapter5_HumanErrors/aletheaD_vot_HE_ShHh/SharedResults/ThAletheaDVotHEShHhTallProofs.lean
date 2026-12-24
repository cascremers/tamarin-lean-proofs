import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.ThAletheaDVotHEShHhTallProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.ThAletheaDVotHEShHhTallProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `aletheaD_vot_HE_ShHh.Tall_As_Rec_D` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem aletheaD_vot_HE_ShHh.Tall_As_Rec_D.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV aletheaD_vot_HE_ShHh.deep aletheaD_vot_HE_ShHh.Tall_As_Rec_D.deep :=
  aletheaD_vot_HE_ShHh.Tall_As_Rec_D.semantics_iff.2 aletheaD_vot_HE_ShHh.Tall_As_Rec_D_proof
#semantics_holds_axioms aletheaD_vot_HE_ShHh.Tall_As_Rec_D.holds via aletheaD_vot_HE_ShHh.Tall_As_Rec_D_proof

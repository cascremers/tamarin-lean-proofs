import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_ShHh.ThAletheaDVotShHhProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_vot_ShHh.Tall_As_Rec_D_7` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_vot_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_ShHh.Tall_As_Rec_D_7.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_vot_ShHh.deep _root_.aletheaD_vot_ShHh.Tall_As_Rec_D_7.deep :=
  aletheaD_vot_ShHh.Tall_As_Rec_D_7.semantics_iff.2 aletheaD_vot_ShHh.Tall_As_Rec_D_7_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_ShHh.Tall_As_Rec_D_7.holds via aletheaD_vot_ShHh.Tall_As_Rec_D_7_proof

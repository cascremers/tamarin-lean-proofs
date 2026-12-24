import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh.ThAletheaDVotSmHhProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_vot_SmHh.Tall_As_Rec_D_8` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_vot_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh.Tall_As_Rec_D_8.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_vot_SmHh.deep _root_.aletheaD_vot_SmHh.Tall_As_Rec_D_8.deep :=
  aletheaD_vot_SmHh.Tall_As_Rec_D_8.semantics_iff.2 aletheaD_vot_SmHh.Tall_As_Rec_D_8_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh.Tall_As_Rec_D_8.holds via aletheaD_vot_SmHh.Tall_As_Rec_D_8_proof

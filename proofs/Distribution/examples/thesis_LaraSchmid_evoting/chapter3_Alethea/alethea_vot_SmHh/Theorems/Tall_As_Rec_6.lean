import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.ThAletheaVotSmHhProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_vot_SmHh.Tall_As_Rec_6` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.Tall_As_Rec_6.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_vot_SmHh.deep _root_.alethea_vot_SmHh.Tall_As_Rec_6.deep :=
  alethea_vot_SmHh.Tall_As_Rec_6.semantics_iff.2 alethea_vot_SmHh.Tall_As_Rec_6_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.Tall_As_Rec_6.holds via alethea_vot_SmHh.Tall_As_Rec_6_proof

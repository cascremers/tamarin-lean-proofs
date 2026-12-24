import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_ShHh.ThAletheaVotShHhProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_vot_ShHh.Tall_As_Rec_4` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_ShHh.Tall_As_Rec_4.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_vot_ShHh.deep _root_.alethea_vot_ShHh.Tall_As_Rec_4.deep :=
  alethea_vot_ShHh.Tall_As_Rec_4.semantics_iff.2 alethea_vot_ShHh.Tall_As_Rec_4_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_ShHh.Tall_As_Rec_4.holds via alethea_vot_ShHh.Tall_As_Rec_4_proof

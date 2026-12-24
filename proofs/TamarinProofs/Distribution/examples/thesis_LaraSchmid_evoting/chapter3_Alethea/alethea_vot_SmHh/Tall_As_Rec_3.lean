import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.ThAletheaVotSmHhProofs
import Generated.Correspondence.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.ThAletheaVotSmHh
import TamarinDyLean.SemanticsHolds

/-- `alethea_vot_SmHh.Tall_As_Rec_3` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.Tall_As_Rec_3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_vot_SmHh.deep _root_.alethea_vot_SmHh.Tall_As_Rec_3.deep :=
  alethea_vot_SmHh.Tall_As_Rec_3.semantics_iff.2 alethea_vot_SmHh.Tall_As_Rec_3_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.Tall_As_Rec_3.holds via alethea_vot_SmHh.Tall_As_Rec_3_proof

import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.ThAletheaVotSmHhProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_vot_SmHh.indivVerif_v` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.indivVerif_v.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_vot_SmHh.deep _root_.alethea_vot_SmHh.indivVerif_v.deep :=
  alethea_vot_SmHh.indivVerif_v.semantics_iff.2 alethea_vot_SmHh.indivVerif_v_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.indivVerif_v.holds via alethea_vot_SmHh.indivVerif_v_proof

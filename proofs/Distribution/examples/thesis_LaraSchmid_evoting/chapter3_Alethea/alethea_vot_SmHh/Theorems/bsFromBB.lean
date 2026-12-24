import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.ThAletheaVotSmHhFromBBProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_vot_SmHh.bsFromBB` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.bsFromBB.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_vot_SmHh.deep _root_.alethea_vot_SmHh.bsFromBB.deep :=
  alethea_vot_SmHh.bsFromBB.semantics_iff.2 alethea_vot_SmHh.bsFromBB_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.bsFromBB.holds via alethea_vot_SmHh.bsFromBB_proof

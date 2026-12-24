import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_ShHh.ThAletheaVotShHhProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_vot_ShHh.indivVerif_b` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_ShHh.indivVerif_b.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_vot_ShHh.deep _root_.alethea_vot_ShHh.indivVerif_b.deep :=
  alethea_vot_ShHh.indivVerif_b.semantics_iff.2 alethea_vot_ShHh.indivVerif_b_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_ShHh.indivVerif_b.holds via alethea_vot_ShHh.indivVerif_b_proof

import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_SmHh.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_sel_SmHh.indivVerif_ps` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_sel_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_SmHh.indivVerif_ps.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_sel_SmHh.deep _root_.alethea_sel_SmHh.indivVerif_ps.deep :=
  alethea_sel_SmHh.indivVerif_ps.semantics_iff.2 alethea_sel_SmHh.indivVerif_ps_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_SmHh.indivVerif_ps.holds via alethea_sel_SmHh.indivVerif_ps_proof

import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_abst_ShHh.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_vot_abst_ShHh.functional` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_abst_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_abst_ShHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_vot_abst_ShHh.deep _root_.alethea_vot_abst_ShHh.functional.deep :=
  alethea_vot_abst_ShHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_abst_ShHh.functional.holds via alethea_vot_abst_ShHh.Replay.proof

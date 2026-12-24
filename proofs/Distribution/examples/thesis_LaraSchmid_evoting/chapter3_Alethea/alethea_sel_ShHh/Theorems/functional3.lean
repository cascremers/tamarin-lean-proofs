import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_ShHh.Replay.functional3
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_sel_ShHh.functional3` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_sel_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_ShHh.functional3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_sel_ShHh.deep _root_.alethea_sel_ShHh.functional3.deep :=
  alethea_sel_ShHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_ShHh.functional3.holds via alethea_sel_ShHh.Replay.proof

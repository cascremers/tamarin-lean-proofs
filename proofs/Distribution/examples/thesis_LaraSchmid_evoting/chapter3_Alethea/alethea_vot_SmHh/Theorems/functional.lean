import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.AletheaVotingSmHhWitnessProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_vot_SmHh.functional` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_vot_SmHh.deep _root_.alethea_vot_SmHh.functional.deep :=
  alethea_vot_SmHh.Replay.functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh.functional.holds via alethea_vot_SmHh.Replay.functional_proof

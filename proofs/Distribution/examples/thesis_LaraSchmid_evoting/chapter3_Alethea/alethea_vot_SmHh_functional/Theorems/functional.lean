import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh_functional.AletheaVotingSmHhFunctionalWitnessProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_vot_SmHh_functional.functional` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_SmHh_functional.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh_functional.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_vot_SmHh_functional.deep _root_.alethea_vot_SmHh_functional.functional.deep :=
  alethea_vot_SmHh_functional.functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh_functional.functional.holds via alethea_vot_SmHh_functional.functional_proof

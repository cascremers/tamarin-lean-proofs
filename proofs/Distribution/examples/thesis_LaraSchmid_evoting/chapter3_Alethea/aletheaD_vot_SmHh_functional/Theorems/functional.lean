import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh_functional.AletheaDVotingSmHhFunctionalWitnessProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_vot_SmHh_functional.functional` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_vot_SmHh_functional.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh_functional.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_vot_SmHh_functional.deep _root_.aletheaD_vot_SmHh_functional.functional.deep :=
  aletheaD_vot_SmHh_functional.functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh_functional.functional.holds via aletheaD_vot_SmHh_functional.functional_proof

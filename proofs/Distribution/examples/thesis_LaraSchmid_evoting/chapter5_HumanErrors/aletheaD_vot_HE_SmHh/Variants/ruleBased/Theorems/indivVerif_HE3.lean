import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.Variants.ruleBased.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_vot_HE_SmHh_ruleBased.indivVerif_HE3` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh+ruleBased.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh_ruleBased.indivVerif_HE3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_vot_HE_SmHh_ruleBased.deep _root_.aletheaD_vot_HE_SmHh_ruleBased.indivVerif_HE3.deep :=
  aletheaD_vot_HE_SmHh_ruleBased.indivVerif_HE3_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh_ruleBased.indivVerif_HE3.holds via aletheaD_vot_HE_SmHh_ruleBased.indivVerif_HE3_proof

import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh.ThAletheaDVotSmHhFromBBProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_vot_SmHh.vsFromBB` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_vot_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh.vsFromBB.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_vot_SmHh.deep _root_.aletheaD_vot_SmHh.vsFromBB.deep :=
  aletheaD_vot_SmHh.vsFromBB.semantics_iff.2 aletheaD_vot_SmHh.vsFromBB_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh.vsFromBB.holds via aletheaD_vot_SmHh.vsFromBB_proof

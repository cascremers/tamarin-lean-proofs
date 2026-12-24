import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_sel_SmHh.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_sel_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_sel_SmHh.indivVerif_D_sel` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_sel_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_sel_SmHh.indivVerif_D_sel.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_sel_SmHh.deep _root_.aletheaD_sel_SmHh.indivVerif_D_sel.deep :=
  aletheaD_sel_SmHh.indivVerif_D_sel.semantics_iff.2 aletheaD_sel_SmHh.indivVerif_D_sel_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_sel_SmHh.indivVerif_D_sel.holds via aletheaD_sel_SmHh.indivVerif_D_sel_proof

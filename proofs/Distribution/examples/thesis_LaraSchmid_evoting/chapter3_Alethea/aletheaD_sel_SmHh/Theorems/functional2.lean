import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_sel_SmHh.Replay.functional2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaD_sel_SmHh.functional2` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_sel_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_sel_SmHh.functional2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaD_sel_SmHh.deep _root_.aletheaD_sel_SmHh.functional2.deep :=
  aletheaD_sel_SmHh.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_sel_SmHh.functional2.holds via aletheaD_sel_SmHh.Replay.proof

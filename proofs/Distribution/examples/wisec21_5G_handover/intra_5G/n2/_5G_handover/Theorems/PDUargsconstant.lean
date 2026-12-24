import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2Proofs
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_n2_handover.PDUargsconstant` of `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.PDUargsconstant.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_n2_handover».deep _root_.«5G_n2_handover».PDUargsconstant.deep :=
  «5G_n2_handover».PDUargsconstant.semantics_iff.2 «5G_n2_handover».PDUargsconstant_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.PDUargsconstant.holds via «5G_n2_handover».PDUargsconstant_proof

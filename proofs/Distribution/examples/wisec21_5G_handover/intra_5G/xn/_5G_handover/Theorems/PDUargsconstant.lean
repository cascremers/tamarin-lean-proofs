import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnProofs
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_xn_handover.PDUargsconstant` of `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.PDUargsconstant.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_xn_handover».deep _root_.«5G_xn_handover».PDUargsconstant.deep :=
  «5G_xn_handover».PDUargsconstant.semantics_iff.2 «5G_xn_handover».PDUargsconstant_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.PDUargsconstant.holds via «5G_xn_handover».PDUargsconstant_proof

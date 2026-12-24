import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnAmfSecrecyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_xn_handover.secret_k_amf` of `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.secret_k_amf.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_xn_handover».deep _root_.«5G_xn_handover».secret_k_amf.deep :=
  «5G_xn_handover».secret_k_amf_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.secret_k_amf.holds via «5G_xn_handover».secret_k_amf_proof

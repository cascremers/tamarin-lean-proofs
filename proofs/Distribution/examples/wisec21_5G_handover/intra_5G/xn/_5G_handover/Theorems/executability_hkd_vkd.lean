import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnHkdVkdProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_xn_handover.executability_hkd_vkd` of `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.executability_hkd_vkd.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_xn_handover».deep _root_.«5G_xn_handover».executability_hkd_vkd.deep :=
  «5G_xn_handover».Replay.executability_hkd_vkd_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.executability_hkd_vkd.holds via «5G_xn_handover».Replay.executability_hkd_vkd_proof

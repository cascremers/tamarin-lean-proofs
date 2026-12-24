import Distribution.examples.wisec21_5G_handover.inter_5G.EPS_to_5GS_over_N26._5G_handover.HandoverEpsTo5gsProofs
import Distribution.examples.wisec21_5G_handover.inter_5G.EPS_to_5GS_over_N26._5G_handover.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `eps_to_5gs_over_n26_handover.secret_k_enb` of `examples/wisec21-5G-handover/inter-5G/EPS_to_5GS_over_N26/5G_handover.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wisec21_5G_handover.inter_5G.EPS_to_5GS_over_N26._5G_handover.secret_k_enb.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.eps_to_5gs_over_n26_handover.deep _root_.eps_to_5gs_over_n26_handover.secret_k_enb.deep :=
  eps_to_5gs_over_n26_handover.secret_k_enb.semantics_iff.2 eps_to_5gs_over_n26_handover.secret_k_enb_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wisec21_5G_handover.inter_5G.EPS_to_5GS_over_N26._5G_handover.secret_k_enb.holds via eps_to_5gs_over_n26_handover.secret_k_enb_proof

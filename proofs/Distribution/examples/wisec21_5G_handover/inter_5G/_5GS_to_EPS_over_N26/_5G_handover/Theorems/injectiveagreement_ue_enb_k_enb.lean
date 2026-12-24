import Distribution.examples.wisec21_5G_handover.inter_5G._5GS_to_EPS_over_N26._5G_handover.Handover5gsToEpsAgreeProofs
import Distribution.examples.wisec21_5G_handover.inter_5G._5GS_to_EPS_over_N26._5G_handover.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5gs_to_eps_over_n26_handover.injectiveagreement_ue_enb_k_enb` of `examples/wisec21-5G-handover/inter-5G/5GS_to_EPS_over_N26/5G_handover.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wisec21_5G_handover.inter_5G._5GS_to_EPS_over_N26._5G_handover.injectiveagreement_ue_enb_k_enb.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5gs_to_eps_over_n26_handover».deep _root_.«5gs_to_eps_over_n26_handover».injectiveagreement_ue_enb_k_enb.deep :=
  «5gs_to_eps_over_n26_handover».injectiveagreement_ue_enb_k_enb.semantics_iff.2 «5gs_to_eps_over_n26_handover».injectiveagreement_ue_enb_k_enb_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wisec21_5G_handover.inter_5G._5GS_to_EPS_over_N26._5G_handover.injectiveagreement_ue_enb_k_enb.holds via «5gs_to_eps_over_n26_handover».injectiveagreement_ue_enb_k_enb_proof

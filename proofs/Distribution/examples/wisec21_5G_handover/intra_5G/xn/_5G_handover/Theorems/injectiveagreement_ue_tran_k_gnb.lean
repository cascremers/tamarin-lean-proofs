import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnAgreeUeTranProofs
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_xn_handover.injectiveagreement_ue_tran_k_gnb` of `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.injectiveagreement_ue_tran_k_gnb.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_xn_handover».deep _root_.«5G_xn_handover».injectiveagreement_ue_tran_k_gnb.deep :=
  «5G_xn_handover».injectiveagreement_ue_tran_k_gnb.semantics_iff.2 «5G_xn_handover».injectiveagreement_ue_tran_k_gnb_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.injectiveagreement_ue_tran_k_gnb.holds via «5G_xn_handover».injectiveagreement_ue_tran_k_gnb_proof

import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.CounterProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.sqn_ue_nodecrease` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.sqn_ue_nodecrease.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».sqn_ue_nodecrease.deep :=
  «5G_aka».sqn_ue_nodecrease_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.sqn_ue_nodecrease.holds via «5G_aka».sqn_ue_nodecrease_proof

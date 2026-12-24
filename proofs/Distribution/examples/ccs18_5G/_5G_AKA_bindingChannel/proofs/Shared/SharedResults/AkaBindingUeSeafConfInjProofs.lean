import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs.Shared.AkaBindingUeSeafConfInjProofs
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs.Shared.AkaBindingUeSeafConfInjProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `5G_aka.injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev` of `examples/ccs18-5G/5G-AKA-bindingChannel/proofs/5G_aka_attack_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.spthy`, `examples/ccs18-5G/5G-AKA-bindingChannel/proofs/5G_aka_attack_weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.spthy`, `examples/ccs18-5G/5G-AKA-bindingChannel/proofs/5G_aka_attack_weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.spthy`, `examples/ccs18-5G/5G-AKA-bindingChannel/proofs/5G_aka_attack_weakagreement_seaf_ue_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.spthy`, `examples/ccs18-5G/5G-AKA-bindingChannel/proofs/5G_aka_attack_weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.spthy`, `examples/ccs18-5G/5G-AKA-bindingChannel/proofs/5G_aka_attack_weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.spthy`, `examples/ccs18-5G/5G-AKA-bindingChannel/proofs/5G_aka_attack_weakagreement_ue_seaf_noRev.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.deep :=
  «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.semantics_iff.2 «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev_proof
#semantics_holds_axioms «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.holds via «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev_proof

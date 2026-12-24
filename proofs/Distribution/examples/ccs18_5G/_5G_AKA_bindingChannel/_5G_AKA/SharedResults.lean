import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.AKABindLabelProofs
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.AKABindLabelProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `5G_aka.injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev` of `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev.deep :=
  «5G_aka».injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev.semantics_iff.2 «5G_aka».injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev_proof
#semantics_holds_axioms «5G_aka».injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev.holds via «5G_aka».injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev_proof

/-- `5G_aka.injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev` of `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.deep :=
  «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.semantics_iff.2 «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev_proof
#semantics_holds_axioms «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.holds via «5G_aka».injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev_proof

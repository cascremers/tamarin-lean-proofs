import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA.ACAKABindBindUeChannelConfProofs
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev` of `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-bindingChannel/5G_AKA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA.weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.deep :=
  fun h => «5G_aka».Replay.refute_weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev («5G_aka».weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA.weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.fails via «5G_aka».Replay.refute_weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev

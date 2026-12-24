import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA.ACAKABindBindSeafKeyConfProofs
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev` of `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-bindingChannel/5G_AKA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA.weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.deep :=
  fun h => «5G_aka».Replay.refute_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev («5G_aka».weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA.weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.fails via «5G_aka».Replay.refute_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev

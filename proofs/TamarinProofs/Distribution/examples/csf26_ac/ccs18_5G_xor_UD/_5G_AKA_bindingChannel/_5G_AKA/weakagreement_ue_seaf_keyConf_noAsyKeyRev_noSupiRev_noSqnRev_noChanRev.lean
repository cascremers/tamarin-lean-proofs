import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA.ACXorAKABindBindUeKeyConfProofs
import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA.Theory
import TamarinDyLean.SemanticsHolds

/-- `5G_aka.weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev` of `examples/csf26-ac/ccs18-5G-xor-UD/5G-AKA-bindingChannel/5G_AKA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA.weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep :=
  fun h => «5G_aka».Replay.refute_weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev («5G_aka».weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA.weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.fails via «5G_aka».Replay.refute_weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev

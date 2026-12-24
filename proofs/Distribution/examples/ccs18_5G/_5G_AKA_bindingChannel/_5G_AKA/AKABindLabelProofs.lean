/-
  Design document §16: the agreement lemmas `injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev` and
  `injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev` of
  `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA.spthy` (5G AKA with binding channels, CCS'18), proven with Bob
  DyLean's methodology, without hypotheses: the invariant of `AKABindInvSetup.lean` (`AKABindInv.lean`), the
  origins of stored facts for the binding channel and for injectivity (`AKABindOrigin.lean`, namespace
  `«5G_aka».BB`), and the bookkeeping lemma `sqn_ue_unique` (`AKABindSourcesProofs.lean`).
-/
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.Theory
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.AKABindOrigin
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.AKABindSourcesProofs

namespace «5G_aka»

/-- **`injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev`**, with Bob DyLean's methodology: the UE whose
    `RES_star` the SEAF checked ran on the SEAF's `K_seaf`, and the binding channel makes it the SUPI the SEAF
    commits to; one SEAF commit per `K_seaf`. -/
theorem injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev_proof : injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev := by exact BB.L1_core

/-- **`injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev`**, with Bob DyLean's methodology: the SEAF
    that made the key confirmation MAC the UE checked ran with the UE on its `K_seaf` (the binding channel names
    the UE's SUPI); the UE uses a sequence number once (`sqn_ue_unique`). -/
theorem injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev_proof : injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev := by exact BB.L2_core sqn_ue_unique_proof

end «5G_aka»

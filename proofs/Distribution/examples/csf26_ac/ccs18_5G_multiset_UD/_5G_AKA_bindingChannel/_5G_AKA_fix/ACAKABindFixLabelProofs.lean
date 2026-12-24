import TamarinDyLean.ProtocolProofs.ACProofSetup
/-
  Design document §16: the agreement lemma `anonymous_injectiveagreement_ue_seaf_kseaf_noKeyRev_noChanRev` of
  `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA_fix.spthy` (5G AKA with binding channels and the fix,
  CCS'18), proven with Bob DyLean's methodology, without hypotheses: the invariant of
  `AKABindFixInvSetup.lean` (`AKABindFixInv.lean`, namespace `«5G_aka_fix».BF`) and the bookkeeping lemma
  `sqn_ue_unique` (`AKABindFixSourcesProofs.lean`).
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA_fix.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA_fix.ACAKABindFixInv
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA_fix.ACAKABindFixSourcesProofs

namespace «5G_aka_fix»

/-- **`anonymous_injectiveagreement_ue_seaf_kseaf_noKeyRev_noChanRev`**, with Bob DyLean's methodology: the SEAF
    released the MAC that the UE checked (`Running_anonymous`), and the UE uses a sequence number once. -/
theorem anonymous_injectiveagreement_ue_seaf_kseaf_noKeyRev_noChanRev_proof : anonymous_injectiveagreement_ue_seaf_kseaf_noKeyRev_noChanRev := BF.L3_core sqn_ue_unique_proof

end «5G_aka_fix»

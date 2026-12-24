/-
  `injectiveagreement_ue_hss_kseaf_noKeyRev` for
  `examples/csf26-ac/ccs18-5G-xor-UD/5G-AKA-nonBindingChannel/5G_AKA_fix.spthy`,
  proven with Bob DyLean's methodology (`ACXorAKAFixInv`) and `ACXorAKAFixSqnUeUniqueProofs.sqn_ue_unique_proof`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Theory
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.ACXorAKAFixInjHelper
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.ACXorAKAFixSqnUeUniqueProofs

namespace «5G_aka_fix»

theorem injectiveagreement_ue_hss_kseaf_noKeyRev_proof : injectiveagreement_ue_hss_kseaf_noKeyRev :=
  FixInv.inj_of_sqn_unique sqn_ue_unique_proof

end «5G_aka_fix»

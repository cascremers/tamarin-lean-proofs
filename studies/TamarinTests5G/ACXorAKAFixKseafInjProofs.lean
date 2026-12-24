/-
  `injectiveagreement_ue_hss_kseaf_noKeyRev` for
  `examples/csf26-ac/ccs18-5G-xor-UD/5G-AKA-nonBindingChannel/5G_AKA_fix.spthy`,
  proven with Bob DyLean's methodology (`ACXorAKAFixInv`) and `ACXorAKAFixSqnUeUniqueProofs.sqn_ue_unique_proof`.
-/
import TamarinTests5G.ACXorAKAFix
import TamarinTests5G.ACXorAKAFixInjHelper
import TamarinTests5G.ACXorAKAFixSqnUeUniqueProofs

namespace «5G_aka_fix»

theorem injectiveagreement_ue_hss_kseaf_noKeyRev_proof : injectiveagreement_ue_hss_kseaf_noKeyRev :=
  FixInv.inj_of_sqn_unique sqn_ue_unique_proof

end «5G_aka_fix»

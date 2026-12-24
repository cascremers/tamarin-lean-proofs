/-
  `injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev` for
  `examples/csf26-ac/ccs18-5G-xor-UD/5G-AKA-bindingChannel/5G_AKA.spthy`,
  ported from `ACAKABindUeSeafConfInjProofs.lean`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA.ACXorAKABindUe
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA.ACXorAKABindSqnUeUniqueProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

theorem injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev_proof :
    injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev :=
  BB.L2_core sqn_ue_unique_proof

end «5G_aka»

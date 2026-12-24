/-
  `injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev` for
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-bindingChannel/5G_AKA.spthy`,
  ported from `AkaBindingUeSeafConfInjProofs.lean`.
-/
import TamarinTests5G.ACAKABind
import TamarinTests5G.ACAKABindUe
import TamarinTests5G.ACAKABindSourcesProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

theorem injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev_proof :
    injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev :=
  BB.L2_core sqn_ue_unique_proof

end «5G_aka»

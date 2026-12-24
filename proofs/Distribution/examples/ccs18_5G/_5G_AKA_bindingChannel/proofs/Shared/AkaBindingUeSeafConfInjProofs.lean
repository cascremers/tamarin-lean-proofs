import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs.Shared.Correspondence
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs.Shared.AkaBindingUe
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs.Shared.SharedResults.AKABindPrintedSourcesProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

theorem injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.deep := by
  apply injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.semantics_iff.2
  exact BB.L2_core (sqn_ue_unique.semantics_iff.1 sqn_ue_unique.holds)

-- The corpus audit also checks the original named proposition.
theorem injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev_proof : injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev :=
  injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev.semantics_iff.1 injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev_semantics

end «5G_aka»

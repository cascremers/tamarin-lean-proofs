import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.InjectiveAgreement.Correspondence.NC_cleanAttack_injectiveagreement_seaf_ue_supi_noRev
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.ExportedModels.AkaExportLabelProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

theorem noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev.deep := by
  apply noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev.semantics_iff.2
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  rcases commit_seafUe hinv (.inr rfl) hi with ⟨h1, -⟩ | h2
  · exact .inl (.inl (h1 t rfl))
  · exact or_assoc.mpr (.inr h2)

-- The corpus audit also checks the original named proposition.
theorem noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev_proof : noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev :=
  noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev.semantics_iff.1 noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev_semantics

end «5G_aka»

import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.InjectiveAgreement.Correspondence.NC_cleanAttack_injectiveagreement_seaf_ue_supi_noRev
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.ExportedModels.AkaExportLabelProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

theorem weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.deep := by
  apply weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.semantics_iff.2
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  rcases commit_seafUe hinv (.inr rfl) hi with ⟨-, h1⟩ | h2
  · exact .inl (.inl h1)
  · exact or_assoc.mpr (.inr h2)

-- The corpus audit also checks the original named proposition.
theorem weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev_proof : weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev :=
  weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.semantics_iff.1 weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev_semantics

end «5G_aka»

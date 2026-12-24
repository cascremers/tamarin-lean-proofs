/-
  `noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev` for
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAExportHelpers

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

open AE

theorem noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev_proof :
    noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  rcases commit_seafUe hinv (.inr rfl) hi with ⟨h1, -⟩ | h2
  · exact .inl (.inl (h1 t rfl))
  · exact or_assoc.mpr (.inr h2)

end «5G_aka»

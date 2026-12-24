/-
  `noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev` for
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAExportLabelHelpers

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

open AE

theorem noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev_proof :
    noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inr rfl) hi).1 t (.inr (.inr rfl))

end «5G_aka»

/-
  `noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev` for
  `examples/csf26-ac/ccs18-5G-xor-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA.ACXorAKAExportLabelHelpers

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

open AE

theorem noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_proof :
    noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inr rfl) hi).2 t (.inl rfl)

end «5G_aka»

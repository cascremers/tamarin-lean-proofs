/-
  `noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev` for
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAExportHelpers

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

open AE

theorem noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev_proof :
    noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "UE", pub "HSS", ⟪pub "snname", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc.1
  rcases hok.2.2.2.2.2 t rfl hmem with ⟨j, hj⟩ | ⟨X, key, r, hr, hX⟩
  · exact .inl ⟨j, act_full hj⟩
  · exact .inr ⟨X, key, r, act_full hr, ri, hri, hX⟩

end «5G_aka»

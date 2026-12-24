/-
  `noninjectiveagreement_ue_hss_snname_noKeyRev` for
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA_fix.spthy`,
  proven with Bob DyLean's methodology (`ACAKAFixInv`).
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.ACAKAFixInv

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix»

open FixInv

theorem noninjectiveagreement_ue_hss_snname_noKeyRev_proof : noninjectiveagreement_ue_hss_snname_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "UE", pub "HSS", ⟪pub "snname", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  rcases hok.2.2.2.1 t rfl hmem with ⟨j, hj⟩ | ⟨X, key, r, hr, hX⟩
  · rw [Trace.erase_prefix] at hj
    exact .inl ⟨j, (actionAt_prefix hj).2⟩
  · rw [Trace.erase_prefix] at hr
    exact .inr ⟨X, key, r, (actionAt_prefix hr).2, ri, hri, hX⟩

end «5G_aka_fix»

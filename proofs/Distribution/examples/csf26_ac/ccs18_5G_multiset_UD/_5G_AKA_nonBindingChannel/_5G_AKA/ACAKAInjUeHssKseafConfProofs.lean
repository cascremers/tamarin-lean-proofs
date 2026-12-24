/-
  `injectiveagreement_ue_hss_kseaf_keyConf_noKeyRev` for
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAExportUe

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

open AE

theorem injectiveagreement_ue_hss_kseaf_keyConf_noKeyRev_proof :
    injectiveagreement_ue_hss_kseaf_keyConf_noKeyRev := by
  intro tr h lin _ a b key i hi
  obtain ⟨es, eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 (eq ▸ lin)
  obtain ⟨trP, rfl, inv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, _, hc⟩ := act_inv inv hi
  rcases hc.2 key rfl with ⟨j, run⟩ | ⟨X, k, r, rev, honest⟩
  · rw [Trace.erase_prefix] at run
    obtain ⟨prior, running⟩ := actionAt_prefix run
    refine .inl ⟨j, ⟨running, prior⟩, ?_⟩
    rintro ⟨a', b', i', other, ne⟩
    exact ne (Orig.ue_conf_unique inv trace_disjoint hes hl eq (Orig.one_use hes hl)
      (eq ▸ other) (eq ▸ hi))
  · exact .inr ⟨X, k, r, act_full rev, ri, hri, honest⟩

end «5G_aka»

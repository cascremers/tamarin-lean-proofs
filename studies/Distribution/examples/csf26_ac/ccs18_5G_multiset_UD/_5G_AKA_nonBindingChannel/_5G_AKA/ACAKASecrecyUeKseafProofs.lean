/-
  `secrecy_ue_kseaf_noKeyRev_noChanRev` for
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAExportLabelHelpers

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

open AE

theorem secrecy_ue_kseaf_noKeyRev_noChanRev_proof : secrecy_ue_kseaf_noKeyRev_noChanRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_key_kc hinv hi

end «5G_aka»

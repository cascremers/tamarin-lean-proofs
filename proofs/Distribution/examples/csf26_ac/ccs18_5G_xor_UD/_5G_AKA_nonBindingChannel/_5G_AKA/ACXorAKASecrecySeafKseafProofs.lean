/-
  `secrecy_seaf_kseaf_noChanRev_noKeyRev` for
  `examples/csf26-ac/ccs18-5G-xor-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA.ACXorAKAExportLabelHelpers

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

open AE

theorem secrecy_seaf_kseaf_noChanRev_noKeyRev_proof : secrecy_seaf_kseaf_noChanRev_noKeyRev := by
  intro tr h _ _ idSN t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_key hinv hi

end «5G_aka»

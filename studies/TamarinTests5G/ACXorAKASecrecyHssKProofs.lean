/-
  `secrecy_hss_k_noKeyRev` for
  `examples/csf26-ac/ccs18-5G-xor-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import TamarinTests5G.ACXorAKA
import TamarinTests5G.ACXorAKAExportLabelHelpers

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

open AE

theorem secrecy_hss_k_noKeyRev_proof : secrecy_hss_k_noKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_k hinv hi

end «5G_aka»

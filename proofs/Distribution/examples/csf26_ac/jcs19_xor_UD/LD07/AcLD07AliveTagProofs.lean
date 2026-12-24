import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.BeyondACXorLD07
import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.AcLD07Authentication

open DY Tamarin
open Tamarin.Notation

namespace LD07.AcAuthentication

theorem alive_tag_proof : alive_tag := by
  intro tr h _ hres k1 kp r kpr i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, z, m, _, hmem, _, _, hall⟩ := act_inv hinv hi
  obtain ⟨j, hj, _⟩ := hall (hres.1 _ _ i ⟨ri, hri, hmem⟩)
  rw [Trace.erase_prefix] at hj
  exact ⟨j, (actionAt_prefix hj).2⟩

end LD07.AcAuthentication

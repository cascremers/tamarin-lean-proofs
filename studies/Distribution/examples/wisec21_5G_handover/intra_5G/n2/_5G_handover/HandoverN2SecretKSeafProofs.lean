/-
  Proof of `secret_k_seaf` for `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2KeyInv

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

open KeyInv

theorem secret_k_seaf_proof : secret_k_seaf := by
  rintro tr h - - p i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_n2_inv tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨S, hk, hS⟩ := hsec.2.1 p rfl
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K p : LAction Action)
  · obtain ⟨j, hKj⟩ := hK
    obtain ⟨hji, hjc⟩ := known_corrupt hinv hKj
    have hk' := seafOk_later (Trace.prefix_le trP i) hk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hji), hk'.2.2] at hjc
    obtain ⟨k, hkrev⟩ := hjc
    exact .inr ⟨S, k, hkrev, ri, hri, hS⟩
  · exact .inl hK

end «5G_n2_handover»

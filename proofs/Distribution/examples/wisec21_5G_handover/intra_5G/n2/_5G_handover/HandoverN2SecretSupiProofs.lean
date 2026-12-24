/-
  Proof of `secret_supi` for `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2KeyInv

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

open KeyInv

theorem secret_supi_proof : secret_supi := by
  rintro tr h - - s i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_n2_inv tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨hs, hS⟩ := hsec.1 s rfl
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K s : LAction Action)
  · obtain ⟨j, hKj⟩ := hK
    obtain ⟨hji, hjc⟩ := known_corrupt hinv hKj
    have hs' := supiOk_later (Trace.prefix_le trP i) hs
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hji), hs'.2.2] at hjc
    rcases hjc with ⟨k, hk⟩ | ⟨j', k, X, sk, hj', hk⟩
    · exact .inr (.inl ⟨s, k, hk, ri, hri, hS⟩)
    · exact .inr (.inr ⟨sk, j', hj', X, k, hk⟩)
  · exact .inl hK

end «5G_n2_handover»

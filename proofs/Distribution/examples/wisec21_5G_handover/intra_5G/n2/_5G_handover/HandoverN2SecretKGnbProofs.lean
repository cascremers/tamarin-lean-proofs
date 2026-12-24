/-
  Proof of `secret_k_gnb` for `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2KeyInv

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

open KeyInv

theorem secret_k_gnb_proof : secret_k_gnb := by
  rintro tr h - - p q r s i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_n2_inv tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨S, K, k_amf, hr_eq, hs, hk, hkd_amf, hS⟩ := hsec.2.2.2.1 r rfl
  obtain ⟨_, _, _, hkd⟩ := act_inv hinv hj
  obtain ⟨hq_eq, hr2⟩ := hkd.2.1 r rfl
  have h1 : KDF K S = q := (kdf_inj (hr_eq.symm.trans hr2)).1
  obtain ⟨rfl, rfl⟩ := kdf_inj (h1.trans hq_eq)
  subst hr_eq
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K (KDF (KDF K S) MAX) : LAction Action)
  · obtain ⟨k, hKk⟩ := hK
    obtain ⟨hji, hjc⟩ := known_corrupt hinv hKk
    have hs' := supiOk_later (Trace.prefix_le trP i) hs
    have hk' := seafOk_later (Trace.prefix_le trP i) hk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hji)] at hjc
    rcases k_gnb0_corrupt hinv hs' hk' hjc with ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨⟨k1, hk1⟩, hsc⟩
    · exact .inr (.inl ⟨S, k', hk', ri, hri, hS⟩)
    · have hkd' := actionAt_later (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hkd_amf
      exact .inr (.inr (.inl ⟨K, KDF K S, S, k_amf, by rw [← h1]; exact hkd',
        .inl ⟨S, k', by rw [← h1]; exact hk', ri, hri, hS⟩⟩))
    · rcases hsc with ⟨k2, hk2⟩ | ⟨j', k', X, sk, hj', hk'⟩
      · exact .inr (.inr (.inr ⟨⟨S, k1, hk1, ri, hri, hS⟩, .inl ⟨S, k2, hk2, ri, hri, hS⟩⟩))
      · exact .inr (.inr (.inr ⟨⟨S, k1, hk1, ri, hri, hS⟩, .inr ⟨sk, j', hj', X, k', hk'⟩⟩))
  · exact .inl hK

end «5G_n2_handover»

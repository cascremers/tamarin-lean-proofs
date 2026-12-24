/-
  Proof of `secret_k_gnb_star` for `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXn
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnKeyInv

open DY Tamarin
open Tamarin.Notation

namespace «5G_xn_handover»

open KeyInv

theorem secret_k_gnb_star_proof : secret_k_gnb_star := by
  rintro tr h - - p q r s t i j ⟨hi, hj1, hj2⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨S, K, T, hs, hk, hfT, -, hrf, hS, hT⟩ := hsec.2.2 r rfl
  obtain ⟨rj, hrj, -, hkd⟩ := act_inv hinv hj1
  obtain ⟨hq, hbind⟩ := hkd.2.2 r rfl
  obtain ⟨rj2, hrj2, hmem2⟩ := hj2
  have heqrj : rj2 = rj := by
    simp only [Trace.EventLoggedAt] at hrj hrj2
    rw [hrj] at hrj2; cases hrj2; rfl
  subst heqrj
  obtain ⟨T', hr', ht'⟩ := hbind t hmem2
  have hmatch : t = KDF (KDF K S) MAX ∧ T' = T ∨ t = KDF (KDF K S) (KDF (KDF K S) MAX) ∧ T' = T := by
    rcases hrf with h1 | h1
    · obtain ⟨ht1, hT1⟩ := kdf_inj (hr'.symm.trans h1)
      exact .inl ⟨ht1, hT1⟩
    · obtain ⟨ht1, hT1⟩ := kdf_inj (hr'.symm.trans h1)
      exact .inr ⟨ht1, hT1⟩
  have hSKq : K = p ∧ S = s ∧ q = KDF K S := by
    rcases hmatch with ⟨ht1, -⟩ | ⟨ht1, -⟩
    · rcases ht' with h2 | h2
      · have hq1 : KDF K S = q := (kdf_inj (ht1.symm.trans h2)).1
        obtain ⟨rfl, rfl⟩ := kdf_inj (hq1.trans hq)
        exact ⟨rfl, rfl, hq1.symm⟩
      · exact absurd (kdf_inj (ht1.symm.trans h2)).2 kdf_ne_pub.symm
    · rcases ht' with h2 | h2
      · exact absurd (kdf_inj (ht1.symm.trans h2)).2 kdf_ne_pub
      · have hq1 : KDF K S = q := (kdf_inj (ht1.symm.trans h2)).1
        obtain ⟨rfl, rfl⟩ := kdf_inj (hq1.trans hq)
        exact ⟨rfl, rfl, hq1.symm⟩
  obtain ⟨rfl, rfl, hqeq⟩ := hSKq
  have hrT : r = KDF t T := by
    rcases hmatch with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hr'
  have htform : t = KDF (KDF K S) MAX ∨ t = KDF (KDF K S) (KDF (KDF K S) MAX) :=
    hmatch.imp And.left And.left
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K r : LAction Action)
  · obtain ⟨k, hKk⟩ := hK
    obtain ⟨hji, hjc⟩ := known_corrupt hinv hKk
    have hs' := supiOk_later (Trace.prefix_le trP i) hs
    have hk' := seafOk_later (Trace.prefix_le trP i) hk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hji), hrT] at hjc
    rcases k_gnb_star_corrupt hinv hs' hk' hfT htform hjc with
        ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ | ⟨n, k', hk'⟩ | ⟨k', hk'⟩
    · exact .inr (.inl ⟨S, k', by rw [hrT]; exact hk', ri, hri, hS⟩)
    · exact .inr (.inr (.inl ⟨S, k', by rw [hqeq]; exact hk', ri, hri, hS⟩))
    · exact .inr (.inr (.inr (.inl ⟨⟨S, k1, hk1, ri, hri, hS⟩, ⟨S, k2, hk2, ri, hri, hS⟩⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨S, n, k', hk', ri, hri, hS⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨T, k', hk', ri, hri, hT⟩))))
  · exact .inl hK

end «5G_xn_handover»

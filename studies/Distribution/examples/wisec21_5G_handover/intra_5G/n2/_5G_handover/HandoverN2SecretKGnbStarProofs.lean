/-
  Proof of `secret_k_gnb_star` for `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2KeyInv

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

open KeyInv

theorem secret_k_gnb_star_proof : secret_k_gnb_star := by
  rintro tr h - - p q r s t i j ⟨hi, hj1, hj2⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_n2_inv tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨S, K, C, T, q', k_amf, hs, hk, hfT, hrf, hkd_amf, huc_C, hS, hC⟩ := hsec.2.2.2.2 r rfl
  obtain ⟨rj, hrj, -, hkd⟩ := act_inv hinv hj1
  obtain ⟨rj2, hrj2, hmem2⟩ := hj2
  have heqrj : rj2 = rj := by
    simp only [Trace.EventLoggedAt] at hrj hrj2
    rw [hrj] at hrj2; cases hrj2; rfl
  subst heqrj
  obtain ⟨T', -, hr', hqt'⟩ := hkd.2.2 r rfl t hmem2
  have hmatch : K = p ∧ S = s ∧ q' = q ∧ T' = T ∧
      ((q = KDF K S ∧ t = KDF q (KDF q (KDF q MAX))) ∨
       (q = KDF (KDF K S) K01 ∧ t = KDF q MAX)) := by
    rcases hrf with ⟨hq1, hr1⟩ | ⟨hq1, hr1⟩
    · obtain ⟨ht1, hTeq⟩ := kdf_inj (hr'.symm.trans hr1)
      rcases hqt' with ⟨hq2, ht2⟩ | ⟨hq2, ht2⟩
      · have hqq : q = q' := (kdf_inj (ht2.symm.trans ht1)).1
        obtain ⟨rfl, rfl⟩ := kdf_inj ((hq1.symm.trans hqq.symm).trans hq2)
        exact ⟨rfl, rfl, hqq.symm, hTeq, .inl ⟨hq2, ht2⟩⟩
      · exact absurd (kdf_inj (ht2.symm.trans ht1)).2 kdf_ne_pub.symm
    · obtain ⟨ht1, hTeq⟩ := kdf_inj (hr'.symm.trans hr1)
      rcases hqt' with ⟨hq2, ht2⟩ | ⟨hq2, ht2⟩
      · exact absurd (kdf_inj (ht2.symm.trans ht1)).2 kdf_ne_pub
      · have hqq : q = q' := (kdf_inj (ht2.symm.trans ht1)).1
        have h1 := (kdf_inj ((hq1.symm.trans hqq.symm).trans hq2)).1
        obtain ⟨rfl, rfl⟩ := kdf_inj h1
        exact ⟨rfl, rfl, hqq.symm, hTeq, .inr ⟨hq2, ht2⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl, hqt⟩ := hmatch
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K r : LAction Action)
  · obtain ⟨k, hKk⟩ := hK
    obtain ⟨hji, hjc⟩ := known_corrupt hinv hKk
    have hs' := supiOk_later (Trace.prefix_le trP i) hs
    have hk' := seafOk_later (Trace.prefix_le trP i) hk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hji), hr'] at hjc
    have hkd' := actionAt_later (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hkd_amf
    rcases k_gnb_star_corrupt hinv hs' hk' hfT hqt hjc with
        ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨⟨k1, hk1⟩, hsc⟩ | ⟨k', hk'⟩ | ⟨C', huc', ⟨k', hk'⟩⟩
    · exact .inr (.inl ⟨S, k', by rw [hr']; exact hk', ri, hri, hS⟩)
    · exact .inr (.inr (.inl ⟨K, KDF K S, S, k_amf, hkd', .inl ⟨S, k', hk', ri, hri, hS⟩⟩))
    · exact .inr (.inr (.inl ⟨K, KDF K S, S, k_amf, hkd', .inr ⟨S, k', hk', ri, hri, hS⟩⟩))
    · rcases hsc with ⟨k2, hk2⟩ | ⟨j', k', X, sk, hj', hk'⟩
      · exact .inr (.inr (.inr (.inl ⟨⟨S, k1, hk1, ri, hri, hS⟩, .inl ⟨S, k2, hk2, ri, hri, hS⟩⟩)))
      · exact .inr (.inr (.inr (.inl ⟨⟨S, k1, hk1, ri, hri, hS⟩, .inr ⟨sk, j', hj', X, k', hk'⟩⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨S, k', hk', ri, hri, hS⟩))))
    · have hCeq : C = C' := ueCnAct_unique h
        (ueCnAct_later (Trace.erase.mono _ _ (Trace.prefix_le trP i)) huc_C) huc'
      subst hCeq
      exact .inr (.inr (.inr (.inr (.inr ⟨C, k', hk', ri, hri, hC⟩))))
  · exact .inl hK

end «5G_n2_handover»

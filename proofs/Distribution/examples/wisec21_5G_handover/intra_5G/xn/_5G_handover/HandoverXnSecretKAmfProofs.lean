/-
  Proof of `secret_k_amf` for `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXn
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnKeyInv

open DY Tamarin
open Tamarin.Notation

namespace «5G_xn_handover»

open KeyInv

theorem secret_k_amf_proof : secret_k_amf := by
  rintro tr h - - p q s i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨S, K, hq, hs, hk, hS⟩ := hsec.1 q rfl
  obtain ⟨_, _, _, hkd⟩ := act_inv hinv hj
  obtain ⟨-, hq'⟩ := hkd.1 q rfl
  have hSK : K = p ∧ S = s := kdf_inj (hq.symm.trans hq')
  obtain ⟨rfl, rfl⟩ := hSK
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K q : LAction Action)
  · obtain ⟨k, hKk⟩ := hK
    obtain ⟨hji, hjc⟩ := known_corrupt hinv hKk
    have hs' := supiOk_later (Trace.prefix_le trP i) hs
    have hk' := seafOk_later (Trace.prefix_le trP i) hk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hji), hq] at hjc
    rcases k_amf_corrupt hinv hs' hk' hjc with ⟨k', hk'⟩ | ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    · exact .inr (.inl ⟨S, k', by rw [hq]; exact hk', ri, hri, hS⟩)
    · exact .inr (.inr ⟨⟨S, k1, hk1, ri, hri, hS⟩, ⟨S, k2, hk2, ri, hri, hS⟩⟩)
  · exact .inl hK

end «5G_xn_handover»

/- Standard secrecy and non-injective agreement wrappers over `ACXorAKAExportHelpers`. -/
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA.ACXorAKAExportHelpers

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».AE

section LabelHelpers

variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

/-- A `Subscribe` of a subscriber's SUPI names its home network. -/
theorem subAt_hn {s h k q h' : Bytes} (hsub : subRel s h k q trP.erase) (ha : subAt trP.erase s h') : h' = h := by
  obtain ⟨p, rfl, -, -, hs⟩ := hsub
  obtain ⟨j, hj⟩ := ha
  obtain ⟨ri, hri, -, ⟨⟨p', e, hl⟩, -⟩⟩ := act_inv hinv hj
  obtain rfl : p' = p := freshAt_inj e.symm
  have hjl : j < trP.length := by
    obtain ⟨ri', hri', -⟩ := hj
    have := Trace.lt_length_of_eventLoggedAt _ _ _ hri'
    rw [Trace.length_erase] at this; omega
  rw [Trace.length_prefix] at hl
  obtain rfl : j = p' + 3 := by omega
  obtain ⟨ri2, hri2, -, ⟨-, sqn, hacts⟩⟩ := act_inv hinv hs
  obtain ⟨ri', hri', hm'⟩ := hj
  obtain rfl := eventLoggedAt_unique hri2 hri'
  rw [hacts] at hm'
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, List.not_mem_nil, or_false] at hm'
  rcases hm' with ⟨-, rfl⟩ | h
  · rfl
  · cases h

omit hinv in
theorem hnKey_unique {X Y sk : Bytes} (h1 : hnKey X sk) (h2 : hnKey Y sk) : X = Y := by
  obtain ⟨q, rfl, rfl⟩ := h1
  obtain ⟨q', e, rfl⟩ := h2
  rw [freshAt_inj e]

theorem secret_k {i : Nat} {a t : Bytes} (hi : ActionAt trP.erase i (LAction.user (Action.Secret a (pub "k") t))) :
    (¬∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)) ∨
      ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, -, hs⟩ := act_inv hinv hi
  obtain ⟨supi, idHN, sqn, hsub, hH, hk⟩ := hs.1 rfl
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)
  · right
    obtain ⟨j, hj⟩ := hK
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki),
      ← label_trP (Bytes.wellFormed_of_invariant _ _ hk.1), hk.2.1] at hkc
    obtain ⟨r, hr⟩ := k_revealed hinv (lift_sub hsub) hkc
    exact ⟨idHN, t, r, hr, ri, hri, hH⟩
  · exact .inl hK

theorem secret_key {i : Nat} {a t : Bytes} (hi : ActionAt trP.erase i (LAction.user (Action.Secret a (pub "key") t))) :
    ((¬∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)) ∨
        ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)
  · obtain ⟨j, hj⟩ := hK
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki)] at hkc
    rcases secret_key_corrupt hinv hi hkc with hsc | hk
    · exact .inl (.inr hsc)
    · exact .inr hk
  · exact .inl (.inl hK)

theorem secret_key_kc {i : Nat} {a t : Bytes} (hi : ActionAt trP.erase i (LAction.user (Action.Secret a (pub "key") t))) :
    ((¬∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)) ∨
        ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)
  · obtain ⟨j, hj⟩ := hK
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki)] at hkc
    rcases secret_key_corrupt hinv hi hkc with hsc | hk
    · exact .inr hsc
    · exact .inl (.inr hk)
  · exact .inl (.inl hK)

theorem secret_supi {i : Nat} {a t : Bytes}
    (hi : ActionAt trP.erase i (LAction.user (Action.Secret a (pub "supi") t))) :
    (((¬∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)) ∨
          ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel")))) ∨
        ∃ X k r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "skHN", k⟫)) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      ∃ X s r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "supi", s⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, -, hs⟩ := act_inv hinv hi
  obtain ⟨-, hcase⟩ := hs.2.2 rfl
  rcases hcase with ⟨X, r, hr⟩ | ⟨idHN, k, sqn, hsub, hso, hHs, hH⟩
  · exact .inl (.inl (.inr ⟨X, r, act_full hr⟩))
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)
  · obtain ⟨j, hj⟩ := hK
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki),
      ← label_trP (Bytes.wellFormed_of_invariant _ _ hso.1), hso.2.1] at hkc
    rcases hkc with ⟨r, X, hr⟩ | ⟨X, r, hr⟩ | ⟨idHN', sk, hsa, hnk, r, X, hr⟩
    · obtain ⟨rr, hrr, -, hrev⟩ := act_inv hinv hr
      obtain ⟨-, -, -, -, hm1, -⟩ := hrev.2.1 t rfl
      exact .inr ⟨t, t, r, ⟨rr, hrr, hm1⟩, ri, hri, hHs⟩
    · exact .inl (.inl (.inr ⟨X, r, hr⟩))
    · obtain ⟨rr, hrr, -, hrev⟩ := act_inv hinv hr
      have hX := hrev.2.2 sk rfl
      obtain rfl := hnKey_unique hX hnk
      obtain rfl := subAt_hn hinv (lift_sub hsub) hsa
      exact .inl (.inr ⟨X, sk, r, hr, ri, hri, hH⟩)
  · exact .inl (.inl (.inl hK))

theorem commit_agree {i : Nat} {a b t : Bytes} {c : Bytes → Bytes → Bytes → Action}
    (hc : c = Action.Commit ∨ c = Action.CommitConf) (hi : ActionAt trP.erase i (LAction.user (c a b t))) :
    (∀ x, t = ⟪pub "HSS", pub "UE", ⟪pub "snname", x⟫⟫ ∨ t = ⟪pub "HSS", pub "UE", ⟪pub "supi", x⟫⟫ ∨
        t = ⟪pub "UE", pub "HSS", ⟪pub "supi", x⟫⟫ →
      (∃ j, ActionAt trP.erase j (LAction.user (Action.Running b a t))) ∨
        ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X))) ∧
    (∀ x, t = ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", x⟫⟫ ∨ t = ⟪pub "SEAF", pub "HSS", ⟪pub "supi", x⟫⟫ →
      (∃ j, ActionAt trP.erase j (LAction.user (Action.Running b a t))) ∨
        ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X))) := by
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b t ri.actions (trP.prefix i).erase := by
    rcases hc with rfl | rfl
    · exact hinvc
    · exact hinvc.1
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases hok.1 x hx with ⟨j, hj⟩ | ⟨X, key, r, hr, hX⟩
    · exact .inl ⟨j, act_full hj⟩
    · exact .inr ⟨X, key, r, act_full hr, ri, hri, hX⟩
  · rcases hok.2.1 x hx with ⟨j, hj⟩ | ⟨X, ⟨r, hr⟩, hX⟩
    · exact .inl ⟨j, act_full hj⟩
    · exact .inr ⟨X, r, act_full hr, ri, hri, hX⟩

end LabelHelpers

end «5G_aka».AE

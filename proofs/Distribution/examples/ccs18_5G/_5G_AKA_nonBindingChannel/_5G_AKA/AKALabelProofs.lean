/-
  Design document §16: the secrecy and agreement lemmas of
  examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy (5G AKA, CCS'18), proven with Bob DyLean's methodology, without hypotheses: seven
  secrecy lemmas (the subscriber key `k`, `K_seaf`, the SUPI, at the UE, the SEAF and the HSS) and seven
  agreements (the HSS with the UE on the serving network and the SUPI, the UE with the HSS on the SUPI, the
  SEAF with the HSS on `K_seaf` and the SUPI, also at key confirmation).

  The invariant is `AKAInvSetup` (labels, predicates, invariants of facts and actions); each rule keeps it
  (`AKARulesG1` … `G4`, `rules_ok` in `AKAInv`). Here: a known secret has a corrupt label, which names
  a reveal or a channel compromise; the subscriptions are unique by key (positions, and the one
  `Subscribe` of the subscription's event), so the reveal is by a party honest at the secret. The
  agreements are the action invariant of the commits (`commitOk`).

  Also: secrecy of `K_seaf` at the UE without channel reveals; the UE's agreements with the HSS on the SUPI
  and the serving network at key confirmation; the SEAF's (weak) agreements with the UE; and three
  injective agreements on `K_seaf` (the HSS with the UE and with the SEAF, the SEAF with the HSS), whose
  uniqueness comes from the origins of `Src` and of the linear facts behind a commit (`AKAOrigin`).
-/
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.AKAInv
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.AKAOrigin

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

/-! ## From the invariant to the lemmas -/

section Final

variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

omit hinv in
/-- An action logged in a prefix of the trace is logged in the trace. -/
theorem act_full {i j : Nat} {a : LAction Action} (h : ActionAt (trP.prefix i).erase j a) : ActionAt trP.erase j a := by
  rw [Trace.erase_prefix] at h; exact (actionAt_prefix h).2

/-- Two subscriptions with the same key are one: the same SUPI (positions) and home network (the event
    at `p + 3` logs one `Subscribe`). -/
theorem subRel_unique {s h k q s' h' q' : Bytes} (h1 : subRel s h k q trP.erase) (h2 : subRel s' h' k q' trP.erase) :
    s = s' ∧ h = h' := by
  obtain ⟨p, rfl, ek, -, hs⟩ := h1
  obtain ⟨p', rfl, ek', -, hs'⟩ := h2
  obtain rfl : p = p' := by have := freshAt_inj (ek.symm.trans ek'); omega
  refine ⟨rfl, ?_⟩
  obtain ⟨ri, hri, -, ⟨-, sqn, hacts⟩⟩ := act_inv hinv hs
  obtain ⟨ri', hri', hm'⟩ := hs'
  obtain rfl := eventLoggedAt_unique hri hri'
  rw [hacts] at hm'
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, List.not_mem_nil, or_false] at hm'
  rcases hm' with ⟨-, rfl⟩ | h
  · rfl
  · cases h

/-- A subscription whose key is revealed: the reveal by its home network is logged. -/
theorem k_revealed {s h k q : Bytes} (hsub : subRel s h k q trP.erase) (hk : revOf trP.erase ⟪pub "k", k⟫) :
    ∃ r, ActionAt trP.erase r (LAction.user (Action.Rev h ⟪pub "k", k⟫)) := by
  obtain ⟨r, X, hr⟩ := hk
  obtain ⟨ri, hri, -, hrev⟩ := act_inv hinv hr
  obtain ⟨s2, h2, q2, hsub2, -, hm2⟩ := hrev.1 k rfl
  obtain ⟨-, rfl⟩ := subRel_unique hinv hsub (subRel_later (Trace.erase.mono _ _ (Trace.prefix_le trP r)) hsub2)
  exact ⟨r, ri, hri, hm2⟩

/-- A `Running` with a `RES_star` names a UE's `RES_star`. -/
theorem resPub_shape {r : Bytes} (h : resPub trP.erase r) : ∃ k R sn, r = resStar k R sn := by
  obtain ⟨j, a, b, hj⟩ := h
  obtain ⟨ri, hri, -, hrun⟩ := act_inv hinv hj
  obtain ⟨k, R, sn, -, -, -, e, -⟩ := hrun r rfl
  exact ⟨k, R, sn, e⟩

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

omit hinv in
theorem lift_sub {i : Nat} {s h k q : Bytes} (hsub : subRel s h k q (trP.prefix i).erase) : subRel s h k q trP.erase :=
  subRel_later (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hsub

/-- **Secrecy of a subscriber key**: a known key `k` of a `Secret(_, 'k', k)` was revealed, and the
    reveal by its home network, honest at the secret, is logged. -/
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

/-- **Secrecy of `K_seaf`**: a known `K_seaf = KDF(KDF(<CK, IK>, <SNID, s>), SNID)` of a `Secret(_, 'key', _)`:
    the serving network's channels were compromised, or its key was revealed (a UE's `RES_star` is not
    a `K_seaf`, nor its inner derivation, since `s` is not a pair). -/
theorem secret_key {i : Nat} {a t : Bytes} (hi : ActionAt trP.erase i (LAction.user (Action.Secret a (pub "key") t))) :
    ((¬∃ j, ActionAt trP.erase j (LAction.K t : LAction Action)) ∨
        ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, -, hs⟩ := act_inv hinv hi
  obtain ⟨-, hcase⟩ := hs.2.1 rfl
  rcases hcase with ⟨X, ⟨r, hr⟩, hX⟩ | ⟨k, R, sn, s, supi, idHN, sqn, rfl, hsub, hk, hsn, hH, -, -, hnp⟩
  · exact .inl (.inr ⟨X, r, act_full hr, ri, hri, hX⟩)
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K (kseaf k R sn s) : LAction Action)
  · obtain ⟨j, hj⟩ := hK
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki)] at hkc
    rcases kseaf_corrupt hkc with ⟨⟨r, hr⟩, -⟩ | hp | hp | hkc'
    · exact .inl (.inr ⟨sn, r, hr, ri, hri, hsn⟩)
    · exfalso
      obtain ⟨k', R', sn', e⟩ := resPub_shape hinv hp
      have e' : node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn] =
          node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
        rw [← hKDF, ← hKDF]; exact e
      have := (node_inj e').2
      simp only [List.cons.injEq, and_true] at this
      have h1 := this.1
      rw [hKDF, hpair] at h1
      exact absurd (node_inj h1).1 (by decide)
    · exfalso
      obtain ⟨k', R', sn', e⟩ := resPub_shape hinv hp
      have e' : node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫] =
          node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
        rw [← hKDF, ← hKDF]; exact e
      have := (node_inj e').2
      simp only [List.cons.injEq, and_true] at this
      have h2 := this.2
      rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h2
      have h3 := (node_inj h2).2
      simp only [List.cons.injEq, and_true] at h3
      exact hnp _ _ (by simpa [tuple] using h3.2)
    · right
      rw [← label_trP (Bytes.wellFormed_of_invariant _ _ hk.1), hk.2.1] at hkc'
      obtain ⟨r, hr⟩ := k_revealed hinv (lift_sub hsub) hkc'
      exact ⟨idHN, k, r, hr, ri, hri, hH⟩
  · exact .inl (.inl hK)

/-- `secret_key` for a `K_seaf` whose label is corrupt. -/
theorem secret_key_corrupt {i : Nat} {a t : Bytes}
    (hi : ActionAt trP.erase i (LAction.user (Action.Secret a (pub "key") t)))
    (hkc : (t.label trP).IsCorrupt trP.erase) :
    (∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
      ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, -, hs⟩ := act_inv hinv hi
  obtain ⟨-, hcase⟩ := hs.2.1 rfl
  rcases hcase with ⟨X, ⟨r, hr⟩, hX⟩ | ⟨k, R, sn, s, supi, idHN, sqn, rfl, hsub, hk, hsn, hH, -, -, hnp⟩
  · exact .inl ⟨X, r, act_full hr, ri, hri, hX⟩
  rcases kseaf_corrupt hkc with ⟨⟨r, hr⟩, -⟩ | hp | hp | hkc'
  · exact .inl ⟨sn, r, hr, ri, hri, hsn⟩
  · exfalso
    obtain ⟨k', R', sn', e⟩ := resPub_shape hinv hp
    have e' : node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn] =
        node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
      rw [← hKDF, ← hKDF]; exact e
    have := (node_inj e').2
    simp only [List.cons.injEq, and_true] at this
    have h1 := this.1
    rw [hKDF, hpair] at h1
    exact absurd (node_inj h1).1 (by decide)
  · exfalso
    obtain ⟨k', R', sn', e⟩ := resPub_shape hinv hp
    have e' : node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫] =
        node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
      rw [← hKDF, ← hKDF]; exact e
    have := (node_inj e').2
    simp only [List.cons.injEq, and_true] at this
    have h2 := this.2
    rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h2
    have h3 := (node_inj h2).2
    simp only [List.cons.injEq, and_true] at h3
    exact hnp _ _ (by simpa [tuple] using h3.2)
  · right
    rw [← label_trP (Bytes.wellFormed_of_invariant _ _ hk.1), hk.2.1] at hkc'
    obtain ⟨r, hr⟩ := k_revealed hinv (lift_sub hsub) hkc'
    exact ⟨idHN, k, r, hr, ri, hri, hH⟩

/-- **Secrecy of a SUPI**: a known SUPI of a `Secret(_, 'supi', _)`: some channel was compromised, it was
    revealed (by itself, honest at the secret), or its home network's key was (by the network). -/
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

/-- **The agreements** of `commitOk`, at the commit: its `Running`, a reveal of a key by an honest party of
    the commit, or a compromise of the channels of one. -/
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
    rcases hc with rfl | rfl <;> exact hinvc
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases hok.1 x hx with ⟨j, hj⟩ | ⟨X, key, r, hr, hX⟩
    · exact .inl ⟨j, act_full hj⟩
    · exact .inr ⟨X, key, r, act_full hr, ri, hri, hX⟩
  · rcases hok.2.1 x hx with ⟨j, hj⟩ | ⟨X, ⟨r, hr⟩, hX⟩
    · exact .inl ⟨j, act_full hj⟩
    · exact .inr ⟨X, r, act_full hr, ri, hri, hX⟩

/-- **The SEAF's agreements with the UE** (`commitOk`, third clause), at the commit. -/
theorem commit_seafUe {i : Nat} {a b y : Bytes} {c : Bytes → Bytes → Bytes → Action}
    (hc : c = Action.Commit ∨ c = Action.CommitConf)
    (hi : ActionAt trP.erase i (LAction.user (c a b ⟪pub "SEAF", pub "UE", y⟫))) :
    ((∀ x, y = ⟪pub "supi", x⟫ →
        ∃ j, ActionAt trP.erase j (LAction.user (Action.Running b a ⟪pub "SEAF", pub "UE", y⟫))) ∧
      ∃ t2 j, ActionAt trP.erase j (LAction.user (Action.Running b a t2))) ∨
    (∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
      ActionAt trP.erase i (LAction.user (Action.Honest X))) ∨
    ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
      ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "SEAF", pub "UE", y⟫ ri.actions (trP.prefix i).erase := by
    rcases hc with rfl | rfl <;> exact hinvc
  rcases hok.2.2.1 y rfl with ⟨h1, t2, j, hj⟩ | ⟨X, key, r, hr, hX⟩ | ⟨X, ⟨r, hr⟩, hX⟩
  · exact .inl ⟨fun x hx => let ⟨j', hj'⟩ := h1 x hx; ⟨j', act_full hj'⟩, t2, j, act_full hj⟩
  · exact .inr (.inl ⟨X, key, r, act_full hr, ri, hri, hX⟩)
  · exact .inr (.inr ⟨X, r, act_full hr, ri, hri, hX⟩)

end Final

/-! ## The lemmas -/

/-- **`secrecy_ue_k_noKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_ue_k_noKeyRev_proof : secrecy_ue_k_noKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_k hinv hi

/-- **`secrecy_hss_k_noKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_hss_k_noKeyRev_proof : secrecy_hss_k_noKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_k hinv hi

/-- **`secrecy_hss_kseaf_noChanRev_noKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_hss_kseaf_noChanRev_noKeyRev_proof : secrecy_hss_kseaf_noChanRev_noKeyRev := by
  intro tr h _ _ idHN t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  -- the original groups the disjuncts to the right
  exact or_assoc.mp (secret_key hinv hi)

/-- **`secrecy_seaf_kseaf_noChanRev_noKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_seaf_kseaf_noChanRev_noKeyRev_proof : secrecy_seaf_kseaf_noChanRev_noKeyRev := by
  intro tr h _ _ idSN t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  -- the original groups the disjuncts to the right
  exact or_assoc.mp (secret_key hinv hi)

/-- **`secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof : secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  -- the original groups the disjuncts to the right
  exact or_assoc.mp (or_assoc.mp (secret_supi hinv hi))

/-- **`secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof : secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  -- the original groups the disjuncts to the right
  exact or_assoc.mp (or_assoc.mp (secret_supi hinv hi))

/-- **`secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof : secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  -- the original groups the disjuncts to the right
  exact or_assoc.mp (or_assoc.mp (secret_supi hinv hi))

/-- **`noninjectiveagreement_hss_ue_snname_noKeyRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_hss_ue_snname_noKeyRev_proof : noninjectiveagreement_hss_ue_snname_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inl rfl) hi).1 t (.inl rfl)

/-- **`noninjectiveagreement_hss_ue_supi_noKeyRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_hss_ue_supi_noKeyRev_proof : noninjectiveagreement_hss_ue_supi_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inl rfl) hi).1 t (.inr (.inl rfl))

/-- **`noninjectiveagreement_ue_hss_supi_noKeyRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_ue_hss_supi_noKeyRev_proof : noninjectiveagreement_ue_hss_supi_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inl rfl) hi).1 t (.inr (.inr rfl))

/-- **`noninjectiveagreement_seaf_hss_kseaf_noChanRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_seaf_hss_kseaf_noChanRev_proof : noninjectiveagreement_seaf_hss_kseaf_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inl rfl) hi).2 t (.inl rfl)

/-- **`noninjectiveagreement_seaf_hss_supi_noChanRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_seaf_hss_supi_noChanRev_proof : noninjectiveagreement_seaf_hss_supi_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inl rfl) hi).2 t (.inr rfl)

/-- **`noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_proof : noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inr rfl) hi).2 t (.inl rfl)

/-- **`noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev_proof : noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inr rfl) hi).2 t (.inr rfl)

/-- **`secrecy_ue_kseaf_noKeyRev_noChanRev`**, with Bob DyLean's methodology. -/
theorem secrecy_ue_kseaf_noKeyRev_noChanRev_proof : secrecy_ue_kseaf_noKeyRev_noChanRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  rcases secret_key hinv hi with (h1 | h1) | h1
  · exact .inl h1
  · exact .inr (.inr h1)
  · exact .inr (.inl h1)

/-- **`noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev_proof : noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree hinv (.inr rfl) hi).1 t (.inr (.inr rfl))

/-- **`noninjectiveagreement_seaf_ue_supi_noKeyRev_noChanRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_seaf_ue_supi_noKeyRev_noChanRev_proof : noninjectiveagreement_seaf_ue_supi_noKeyRev_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  rcases commit_seafUe hinv (.inl rfl) hi with ⟨h1, -⟩ | h2
  · exact .inl (h1 t rfl)
  · exact .inr h2

/-- **`noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev_proof : noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  rcases commit_seafUe hinv (.inr rfl) hi with ⟨h1, -⟩ | h2
  · exact .inl (h1 t rfl)
  · exact .inr h2

/-- **`weakagreement_seaf_ue_noKeyRev_noChanRev`**, with Bob DyLean's methodology. -/
theorem weakagreement_seaf_ue_noKeyRev_noChanRev_proof : weakagreement_seaf_ue_noKeyRev_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  rcases commit_seafUe hinv (.inl rfl) hi with ⟨-, h1⟩ | h2
  · exact .inl h1
  · exact .inr h2

/-- **`weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev`**, with Bob DyLean's methodology. -/
theorem weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev_proof : weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  rcases commit_seafUe hinv (.inr rfl) hi with ⟨-, h1⟩ | h2
  · exact .inl h1
  · exact .inr h2

/-- **`injectiveagreement_hss_ue_kseaf_noKeyRev`**, with Bob DyLean's methodology: the UE whose `RES_star`
    the HSS received ran on its `K_seaf` with the counter of the MAC it checked, whose `Src` is the HSS's own
    (one `Src` per `RAND`), so on the HSS's `K_seaf`, before the commit; the HSS's commits on one `K_seaf`
    are one step (`Orig.hss_kseaf_unique`). -/
theorem injectiveagreement_hss_ue_kseaf_noKeyRev_proof : injectiveagreement_hss_ue_kseaf_noKeyRev := by
  intro tr h hlin _ a b t i hi
  have hd : TraceDisjoint Fact Action := trace_disjoint
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable hd h
  have hl : LinearE es := (linear_build hd es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  rcases hok.2.2.2.1 t rfl with ⟨k, R, sn, Sqn, S, j, j1, j2, rfl, hj, hj1, hj2⟩ | ⟨X, key, r, hr, hX⟩
  · have hAU := Orig.src_unique hd hes hl (hes_eq ▸ act_full hj1) (hes_eq ▸ act_full hj2)
    have hS : S = Sqn := by
      have e1 := (tuple_inj sig_known rfl (by simp) hAU)
      simp only [List.cons.injEq, and_true] at e1
      rw [hf1, hf1] at e1
      have e2 := (node_inj e1.2).2
      simp only [List.cons.injEq, and_true, true_and] at e2
      have e3 := tuple_inj sig_known rfl (xs := [S, R]) (ys := [Sqn, R]) (by simp) e2
      simp only [List.cons.injEq, and_true] at e3
      exact e3
    subst hS
    refine .inl ⟨j, act_full hj, ?_, ?_⟩
    · obtain ⟨rj, hrj, -⟩ := hj
      have hlen := Trace.lt_length_of_eventLoggedAt _ _ _ hrj
      rw [Trace.length_erase, Trace.length_prefix] at hlen
      omega
    · rintro ⟨a2, b2, i2, hi2, hne⟩
      exact hne (Orig.hss_kseaf_unique hd hes hl (hes_eq ▸ hi) (hes_eq ▸ hi2)).symm
  · exact .inr ⟨X, key, r, act_full hr, ri, hri, hX⟩

/-- **`injectiveagreement_hss_seaf_kseaf_noChanRev`**, with Bob DyLean's methodology: the SEAF whose `ac` the
    HSS received ran on the `K_seaf` of the `aia` whose `RAND` it names (`SHA256(RES_star, RAND)`), from the HSS
    step with that `RAND`, whose `Src` is the HSS's own (one `Src` per `RAND`), so on the HSS's `K_seaf`, before
    the commit; the HSS's commits on one `K_seaf` are one step (`Orig.hss_kseaf_unique_seaf`). -/
theorem injectiveagreement_hss_seaf_kseaf_noChanRev_proof : injectiveagreement_hss_seaf_kseaf_noChanRev := by
  intro tr h hlin _ a b t i hi
  have hd : TraceDisjoint Fact Action := trace_disjoint
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable hd h
  have hl : LinearE es := (linear_build hd es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  rcases hok.2.2.2.2.1 t rfl with ⟨k, R, sn, Sqn, S, j, j1, j2, rfl, hj, hj1, hj2⟩ | ⟨X, ⟨r, hr⟩, hX⟩
  · have hAU := Orig.src_unique hd hes hl (hes_eq ▸ act_full hj1) (hes_eq ▸ act_full hj2)
    have hS : S = Sqn := by
      have e1 := (tuple_inj sig_known rfl (by simp) hAU)
      simp only [List.cons.injEq, and_true] at e1
      rw [hf1, hf1] at e1
      have e2 := (node_inj e1.2).2
      simp only [List.cons.injEq, and_true, true_and] at e2
      have e3 := tuple_inj sig_known rfl (xs := [S, R]) (ys := [Sqn, R]) (by simp) e2
      simp only [List.cons.injEq, and_true] at e3
      exact e3
    subst hS
    refine .inl ⟨j, act_full hj, ?_, ?_⟩
    · obtain ⟨rj, hrj, -⟩ := hj
      have hlen := Trace.lt_length_of_eventLoggedAt _ _ _ hrj
      rw [Trace.length_erase, Trace.length_prefix] at hlen
      omega
    · rintro ⟨a2, b2, i2, hi2, hne⟩
      exact hne (Orig.hss_kseaf_unique_seaf hd hes hl (hes_eq ▸ hi) (hes_eq ▸ hi2)).symm
  · exact .inr ⟨X, r, act_full hr, ri, hri, hX⟩

/-- **`injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev`**, with Bob DyLean's methodology: the HSS ran
    with the SEAF on its `K_seaf` (`commitOk`), before the commit; another commit on that `K_seaf` would come from
    the same HSS step through the same channel steps, so it is the same step, unless the attacker injected an
    `aia` with that `K_seaf` (`Orig.seaf_kseaf_unique`), whose label is then corrupt: a reveal of the key or a
    compromise of the channels of a party honest at the commit (`secret_key_corrupt`, with the commit's
    `Secret`). -/
theorem injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev_proof :
    injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev := by
  intro tr h hlin _ a b t i hi
  have hd : TraceDisjoint Fact Action := trace_disjoint
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable hd h
  have hl : LinearE es := (linear_build hd es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  have hsec : ActionAt trP.erase i (LAction.user (Action.Secret ⟪pub "SEAF", a⟫ (pub "key") t)) :=
    hes_eq ▸ Orig.aca_secret hd hes hl (hes_eq ▸ hi)
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  rcases hok.2.1 t (.inl rfl) with ⟨j, hj⟩ | ⟨X, ⟨r, hr⟩, hX⟩
  · by_cases hu : ∃ a2 b2 i2, ActionAt trP.erase i2
        (LAction.user (Action.Commit a2 b2 ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫)) ∧ ¬i2 = i
    · obtain ⟨a2, b2, i2, hi2, hne⟩ := hu
      rcases Orig.seaf_kseaf_unique hd hes hl (hes_eq ▸ hi) (hes_eq ▸ hi2) with e | ⟨q, rq, R, HX, AU, hq, hm⟩
      · exact absurd e.symm hne
      · have hinj : ActionAt trP.erase q
            (LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, t, AU⟫⟫)) :=
          hes_eq ▸ (actionAt_build hd es q _).2 ⟨rq, hq, hm⟩
        obtain ⟨_, -, -, hpub0⟩ := act_inv hinv hinj
        have hpub : (⟪pub "aia", ⟪R, HX, t, AU⟫⟫ : Bytes).Publishable (trP.prefix q) := hpub0
        have h4 := tuple_args_publishable sig_known rfl (xs := [pub "aia", ⟪R, HX, t, AU⟫]) hpub (by simp)
          ⟪R, HX, t, AU⟫ (by simp)
        have ht := tuple_args_publishable sig_known rfl (xs := [R, HX, t, AU]) h4 (by simp) t (by simp)
        have hc := corrupt_of_canFlow
          (Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP q)) ht.2)
        rw [label_trP (Bytes.wellFormed_of_invariant _ _ ht.1)] at hc
        rcases secret_key_corrupt hinv hsec hc with ⟨X, r, hr, hX⟩ | ⟨X, key, r, hr, hX⟩
        · exact .inr (.inr ⟨X, r, hr, hX⟩)
        · exact .inr (.inl ⟨X, key, r, hr, hX⟩)
    · refine .inl ⟨j, act_full hj, ?_, hu⟩
      obtain ⟨rj, hrj, -⟩ := hj
      have hlen := Trace.lt_length_of_eventLoggedAt _ _ _ hrj
      rw [Trace.length_erase, Trace.length_prefix] at hlen
      omega
  · exact .inr (.inr ⟨X, r, act_full hr, ri, hri, hX⟩)

/-- **`noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev`**, with Bob DyLean's methodology: at key confirmation the
    UE checked `f1(K_seaf, 'SEAF')` for its `K_seaf = KDF(KDF(<CK, IK>, <SNID, s>), SNID)`; the MAC was made by a
    SEAF with a `K_seaf` from an HSS that ran with the UE on `idSN`, or its `K_seaf` is known: then that HSS sent
    it to a compromised `idSN` (the label of `K_seaf`), or the key was revealed (`commitOk`). -/
theorem noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev_proof :
    noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "UE", pub "HSS", ⟪pub "snname", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  rcases hok.2.2.2.2.2 t rfl hmem with ⟨j, hj⟩ | ⟨X, key, r, hr, hX⟩
  · exact .inl ⟨j, act_full hj⟩
  · exact .inr ⟨X, key, r, act_full hr, ri, hri, hX⟩

end «5G_aka»

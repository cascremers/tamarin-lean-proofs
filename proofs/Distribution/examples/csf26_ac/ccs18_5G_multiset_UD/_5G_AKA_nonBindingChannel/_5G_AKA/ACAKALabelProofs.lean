/-
  Design document §14 item 38 (D204, D205): `Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/AKAPrintedLabelProofs.lean` ported to
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`, the copy of 5G AKA whose
  multiset union is the user-defined AC symbol `add` (`scripts/port_ac_multiset.py`; the label theory for
  user multisets, `TamarinDyLean/ProtocolProofs/ACLabels.lean`, and the `_ac` proof setup, `TamarinDyLean/ProtocolProofs/ACProofSetup.lean`,
  in place of `KnownEqs`). The original's description follows.
-/
/-
  Design document §16: the secrecy and agreement lemmas of
  examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_cleanAttack_injectiveagreement_seaf_ue_supi_noRev.spthy (the template for the 33 printed copies) (5G AKA, CCS'18), proven with Bob DyLean's methodology, without hypotheses: seven
  secrecy lemmas (the subscriber key `k`, `K_seaf`, the SUPI, at the UE, the SEAF and the HSS) and seven
  agreements (the HSS with the UE on the serving network and the SUPI, the UE with the HSS on the SUPI, the
  SEAF with the HSS on `K_seaf` and the SUPI, also at key confirmation).

  The invariant is `AKAPrintedInvSetup` (labels, predicates, invariants of facts and actions); each rule keeps it
  (`AKAPrintedRulesG1` … `G4`, `rules_ok` in `AKAPrintedInv`). Here: a known secret has a corrupt label, which names
  a reveal or a channel compromise; the subscriptions are unique by key (positions, and the one
  `Subscribe` of the subscription's event), so the reveal is by a party honest at the secret. The
  agreements are the action invariant of the commits (`commitOk`).
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAInv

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
    rcases kseaf_corrupt hkc with ⟨r, hr⟩ | hp | hp | hkc'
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
      rw [tuple_cons_of_free pair_free, tuple_cons_of_free pair_free] at h2
      have h3 := (node_inj h2).2
      simp only [List.cons.injEq, and_true] at h3
      exact hnp _ _ (by simpa [tuple] using h3.2)
    · right
      rw [← label_trP (Bytes.wellFormed_of_invariant _ _ hk.1), hk.2.1] at hkc'
      obtain ⟨r, hr⟩ := k_revealed hinv (lift_sub hsub) hkc'
      exact ⟨idHN, k, r, hr, ri, hri, hH⟩
  · exact .inl (.inl hK)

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
  · rcases hok.2 x hx with ⟨j, hj⟩ | ⟨X, ⟨r, hr⟩, hX⟩
    · exact .inl ⟨j, act_full hj⟩
    · exact .inr ⟨X, r, act_full hr, ri, hri, hX⟩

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
  exact secret_key hinv hi

/-- **`secrecy_seaf_kseaf_noChanRev_noKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_seaf_kseaf_noChanRev_noKeyRev_proof : secrecy_seaf_kseaf_noChanRev_noKeyRev := by
  intro tr h _ _ idSN t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_key hinv hi

/-- **`secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof : secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_supi hinv hi

/-- **`secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof : secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_supi hinv hi

/-- **`secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev`**, with Bob DyLean's methodology. -/
theorem secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof : secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev := by
  intro tr h _ _ supi t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact secret_supi hinv hi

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

end «5G_aka»

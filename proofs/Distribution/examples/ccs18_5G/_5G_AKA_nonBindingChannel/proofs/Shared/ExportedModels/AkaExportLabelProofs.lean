/- Consequences of the invariant for agreement and disclosure of a session key.
Adapted from Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/_5G_AKA/AKALabelProofs.lean for the printed rules. -/
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.InjectiveAgreement.Correspondence.NC_cleanAttack_injectiveagreement_seaf_ue_supi_noRev
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.ExportedModels.AkaExportInv
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.ExportedModels.AkaExportOrigin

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

omit hinv in
theorem lift_sub {i : Nat} {s h k q : Bytes} (hsub : subRel s h k q (trP.prefix i).erase) : subRel s h k q trP.erase :=
  subRel_later (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hsub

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
    rcases hc with rfl | rfl
    · exact hinvc
    · exact hinvc.1
  rcases hok.2.2.1 y rfl with ⟨h1, t2, j, hj⟩ | ⟨X, key, r, hr, hX⟩ | ⟨X, ⟨r, hr⟩, hX⟩
  · exact .inl ⟨fun x hx => let ⟨j', hj'⟩ := h1 x hx; ⟨j', act_full hj'⟩, t2, j, act_full hj⟩
  · exact .inr (.inl ⟨X, key, r, act_full hr, ri, hri, hX⟩)
  · exact .inr (.inr ⟨X, r, act_full hr, ri, hri, hX⟩)

end Final

end «5G_aka»

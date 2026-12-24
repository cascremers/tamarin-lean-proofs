import TamarinDyLean.ProtocolProofs.ACProofSetup
/-
  Design document §16: the invariant of `AKABindFixInvSetup.lean` holds on every trace of
  `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA_fix.spthy` (each rule keeps it: `AKABindFixRules1`,
  `AKABindFixRules2`), and the lemma `anonymous_injectiveagreement_ue_seaf_kseaf_noKeyRev_noChanRev` follows
  from it and the bookkeeping lemma `sqn_ue_unique`.

  A UE's commit on `K_seaf` has the SEAF's `Running_anonymous` before it (the SEAF released the MAC that the
  UE checked), or a reveal or channel compromise of a party honest at the commit (`commitOk`). Two commits
  on the same `K_seaf` are one: `K_seaf` determines the key `k`, `RAND`, the serving network and the
  sequence number `SQN` (from `SQN ⊕ AK`, as `SQN` and `AK` are distinct atoms of the sum), the key
  determines the subscription (positions, and the one `Subscribe` of its event), and the UE uses a sequence
  number once (`sqn_ue_unique`).
-/
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA_fix.ACXorAKABindFixRules1
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA_fix.ACXorAKABindFixRules2

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix».BF

/-- Every rule keeps the invariant. -/
theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, send_secure_ok⟩
  · exact ⟨_, receive_secure_ok⟩
  · exact ⟨_, secureChannel_compromised_in_ok⟩
  · exact ⟨_, secureChannel_compromised_out_ok⟩
  · exact ⟨_, init_servNet_ok⟩
  · exact ⟨_, init_homeNet_ok⟩
  · exact ⟨_, add_subscription_ok⟩
  · exact ⟨_, reveal_Ltk_Sym_ok⟩
  · exact ⟨_, reveal_Ltk_Sqn_ok⟩
  · exact ⟨_, reveal_Ltk_supi_ok⟩
  · exact ⟨_, reveal_sk_HN_ok⟩
  · exact ⟨_, ue_sqn_increase_ok⟩
  · exact ⟨_, ue_send_attachReq_ok⟩
  · exact ⟨_, seaf_receive_attachReq_send_air_ok⟩
  · exact ⟨_, hss_receive_air_send_aia_ok⟩
  · exact ⟨_, seaf_receive_aia_send_authReq_ok⟩
  · exact ⟨_, ue_receive_authReq_freshness_success_send_authResp_ok⟩
  · exact ⟨_, ue_receive_authReq_fail_freshness_send_sync_failure_ok⟩
  · exact ⟨_, seaf_receive_authResp_send_ac_ok⟩
  · exact ⟨_, seaf_receive_syncFailure_send_authSync_ok⟩
  · exact ⟨_, hss_receive_ac_send_aca_ok⟩
  · exact ⟨_, seaf_receive_aca_ok⟩
  · exact ⟨_, hss_receive_authSync_ok⟩
  · exact ⟨_, ue_key_confirmation_ok⟩
  · exact ⟨_, seaf_key_confirmation_check_ok⟩

/-! ## `K_seaf` determines its values -/

/-- `SQN ⊕ AK = SQN' ⊕ AK` for union nodes `SQN`, `SQN'`: `SQN = SQN'`. -/
theorem xor_cancel {S S' k R : Bytes} (hS : ∃ L, S = node "union" L) (hS' : ∃ L, S' = node "union" L)
    (e : xorr(f5(k, R), S) = xorr(f5(k, R), S')) : S = S' := by
  obtain ⟨L1, rfl⟩ := hS
  obtain ⟨L2, rfl⟩ := hS'
  have xf : XAtomU (f5(k, R)) := by rw [hf5]; exact xorArgs_nodeU (by decide) (by decide)
  have x1 : XAtomU (node "union" L1) := xorArgs_nodeU (by decide) (by decide)
  have x2 : XAtomU (node "union" L2) := xorArgs_nodeU (by decide) (by decide)
  have hne1 : f5(k, R) ≠ node "union" L1 := by rw [hf5]; intro h; exact absurd (node_inj h).1 (by decide)
  have hne2 : f5(k, R) ≠ node "union" L2 := by rw [hf5]; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨M1, hM1, -, -, hall1⟩ := mkXor2 xf x1 hne1
  obtain ⟨M2, hM2, -, hmem2, -⟩ := mkXor2 xf x2 hne2
  rw [xor2, xor2, hM1, hM2] at e
  have hM := (node_inj e).2
  rw [← hM] at hmem2
  rcases hall1 _ hmem2 with h | h
  · exact absurd h.symm hne2
  · exact h.symm

/-- **`K_seaf` determines the key, `RAND`, the serving network and `SQN`.** -/
theorem kseafF_inj {k R sn S k' R' sn' S' : Bytes} (hS : ∃ L, S = node "union" L)
    (hS' : ∃ L, S' = node "union" L) (e : kseafF k R sn S = kseafF k' R' sn' S') :
    k = k' ∧ R = R' ∧ sn = sn' ∧ S = S' := by
  simp only [kseafF, hKDF] at e
  have e1 := (node_inj e).2
  simp only [List.cons.injEq, and_true] at e1
  obtain ⟨e2, e3⟩ := e1
  obtain ⟨-, rfl⟩ := pair_inj e3
  have e4 := (node_inj e2).2
  simp only [List.cons.injEq, and_true] at e4
  obtain ⟨e5, e6⟩ := e4
  have e7 := (pair_inj e5).1
  rw [hf3, hf3] at e7
  have e8 := (node_inj e7).2
  simp only [List.cons.injEq, and_true] at e8
  obtain ⟨rfl, rfl⟩ := e8
  exact ⟨rfl, rfl, rfl, xor_cancel hS hS' (pair_inj e6).2⟩

/-! ## From the invariant to the lemma -/

section Final

variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

omit hinv in
/-- An action logged in a prefix of the trace is logged in the trace. -/
theorem act_full {i j : Nat} {a : LAction Action} (h : ActionAt (trP.prefix i).erase j a) : ActionAt trP.erase j a := by
  rw [Trace.erase_prefix] at h; exact (actionAt_prefix h).2

omit hinv in
theorem lift_sub {i : Nat} {s h k q : Bytes} (hsub : subRel s h k q (trP.prefix i).erase) : subRel s h k q trP.erase :=
  subRel_later (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hsub

/-- Two subscriptions with the same key are one: the same SUPI (positions) and home network (the event
    at `p + 3` logs one `Subscribe`). -/
theorem subRel_unique {s h k q s' h' q' : Bytes} (h1 : subRel s h k q trP.erase) (h2 : subRel s' h' k q' trP.erase) :
    s = s' ∧ h = h' := by
  obtain ⟨p, rfl, ek, -, hs⟩ := h1
  obtain ⟨p', rfl, ek', -, hs'⟩ := h2
  obtain rfl : p = p' := by have := freshAt_inj (ek.symm.trans ek'); omega
  refine ⟨rfl, ?_⟩
  obtain ⟨ri, hri, -, ⟨-, sqn, k0, hacts⟩⟩ := act_inv hinv hs
  obtain ⟨ri', hri', hm'⟩ := hs'
  obtain rfl := eventLoggedAt_unique hri hri'
  rw [hacts] at hm'
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, List.not_mem_nil, or_false,
    reduceCtorEq] at hm'
  exact hm'.2.symm

end Final

/-- **`anonymous_injectiveagreement_ue_seaf_kseaf_noKeyRev_noChanRev`**, given `sqn_ue_unique` (proven in
    `AKABindFixSourcesProofs.lean`; the lemma's module combines them). -/
theorem L3_core (huniq : sqn_ue_unique) : anonymous_injectiveagreement_ue_seaf_kseaf_noKeyRev_noChanRev := by
  intro tr h hlin hres a b t i hi
  have hu := huniq tr h hlin hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hc⟩ := act_inv hinv hi
  obtain ⟨hcase, supi, idHN, sqn, k, R, S, hsub, huse, hx, hS⟩ := hc t rfl
  -- injectivity: another commit on `K_seaf` used the same sequence number of the same subscription
  have hone : ¬∃ a2 b2 i2, ActionAt trP.erase i2
      (LAction.user (Action.Commit a2 b2 ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", t⟫⟫)) ∧ ¬i2 = i := by
    rintro ⟨a2, b2, i2, hi2, hne⟩
    obtain ⟨ri2, hri2, -, hc2⟩ := act_inv hinv hi2
    obtain ⟨-, supi2, idHN2, sqn2, k2, R2, S2, hsub2, huse2, hx2, hS2⟩ := hc2 t rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := kseafF_inj hS hS2 (hx.symm.trans hx2)
    obtain ⟨rfl, rfl⟩ := subRel_unique hinv (lift_sub hsub) (lift_sub hsub2)
    exact hne (hu supi idHN S i2 i ⟨⟨ri2, hri2, huse2⟩, ⟨ri, hri, huse⟩⟩)
  rcases hcase with ⟨j, hj⟩ | ⟨X, key, r, hr, hX⟩ | ⟨X, ⟨r, hr⟩, hX⟩
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact .inl (.inl ⟨j, ⟨hj', hlt⟩, hone⟩)
  · exact .inl (.inr ⟨X, key, r, act_full hr, ri, hri, hX⟩)
  · exact .inr ⟨X, r, act_full hr, ri, hri, hX⟩

end «5G_aka_fix».BF

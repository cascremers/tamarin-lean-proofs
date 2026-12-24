/-
  Design document §14 item 38 (D204, D205): `injectiveagreement_hss_seaf_kseaf_noChanRev` of
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`, the copy of 5G AKA (CCS'18)
  whose multiset union is the user-defined AC symbol `add`. Its other agreements are proven with labels
  (`ACAKALabelProofs.lean`); this one is proven from the origins of stored facts alone (the origin kit, D82, of
  `ACAKASourcesProofs.lean`), without labels and without hypotheses.

  The HSS's `Commit(idHN, idSN, <'HSS','SEAF','K_seaf', K>)` consumes a `RcvS` of the `ac` message
  `<'ac', XRES_star, suci, '5G', idSN>` and the `St_1_HSS` of its `aia` step. The `RcvS` comes through the
  secure channel (`receive_secure`, `send_secure`) from the `SndS` of a SEAF step
  `seaf_receive_authResp_send_ac` of `idSN`, or the attacker injected it (`secureChannel_compromised_in`, which
  logs `Rev(idSN, 'secureChannel')`, and the commit logs `Honest(idSN)`). The SEAF step consumed the
  `St_2_SEAF` of its `aia` step `seaf_receive_aia_send_authReq`, which logged `Running(idSN, idHN,
  <'HSS','SEAF','K_seaf', K'>)` before the commit, for the `K'` of the `aia` it received, whose `HXRES_star` is
  `SHA256(XRES_star, RAND)`. That `aia` comes through the channel from an HSS step, or was injected (then
  `Rev(idHN, 'secureChannel')`, and the commit logs `Honest(idHN)`). The HSS step's `XRES_star` names its `k`,
  `RAND` and `idSN` (free functions), so its `RAND` is the commit's, and one HSS step generates a `RAND`: the
  step is the commit's own `aia` step, with the commit's counter, so `K' = K` (up to the order of the
  exclusive or). The commits on one `K` are one step: `K` names the fresh `RAND` of the consumed `St_1_HSS`
  (as in `AKAOrigin.lean`, `hss_kseaf_unique_seaf`).
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKASourcesProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

namespace LastInj

theorem tup1 (x : Bytes) : tuple sig [x] = x := rfl

theorem node_eq' {f g : String} {a b : List Bytes} : node f a = node g b ↔ f = g ∧ a = b :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- Refute (or decompose) equations between tagged tuples. -/
macro "tag_simp" h:ident : tactic => `(tactic|
  ((simp only [tuple_cons_of_free pair_free, tup1, node_eq', List.cons.injEq, pub_eq_pub] at $h:ident) <;>
    (try simp at $h:ident)))

theorem hKDF (a b : Bytes) : KDF(a, b) = node "KDF" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hSHA (a b : Bytes) : SHA256(a, b) = node "SHA256" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hf2 (a b : Bytes) : f2(a, b) = node "f2" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hf3 (a b : Bytes) : f3(a, b) = node "f3" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hf4 (a b : Bytes) : f4(a, b) = node "f4" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _

/-- Exclusive or is commutative (`mkXor` sorts its arguments). -/
theorem xor_comm' (a b : Bytes) : xor(a, b) = xor(b, a) := by
  rw [app_xor sig_xor, app_xor sig_xor]
  exact mkXor_eq_of_parity (fun x => by simp [List.count_append, Nat.add_comm])

/-- The HSS's `aia` message, printed flat (its `AUTN` is a pair), against a received one. -/
theorem aia_inj3 {a b c x f R x1 x2 AU : Bytes}
    (h : ⟪pub "aia", a, b, c, x, f⟫ = ⟪pub "aia", R, x1, x2, AU⟫) : a = R ∧ b = x1 ∧ c = x2 := by
  have h' : ⟪pub "aia", a, b, c, ⟪x, f⟫⟫ = ⟪pub "aia", R, x1, x2, AU⟫ := h
  have h1 := tuple_inj_of_free pair_free (by simp) h'
  simp only [List.cons.injEq, and_true] at h1
  exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1⟩

/-- `K_seaf` names its `RAND`. -/
theorem kseaf_R {k R sn s k' R' sn' s' : Bytes}
    (e : KDF(KDF(⟪f3(k, R), f4(k, R)⟫, ⟪⟪pub "5G", sn⟫, s⟫), ⟪pub "5G", sn⟫) =
      KDF(KDF(⟪f3(k', R'), f4(k', R')⟫, ⟪⟪pub "5G", sn'⟫, s'⟫), ⟪pub "5G", sn'⟫)) : R = R' := by
  simp only [hKDF, hf3, hf4, tuple_cons_of_free pair_free, tup1, node_eq', List.cons.injEq, and_true, true_and] at e
  exact e.1.1.1.2

section Uniq

variable (hd : TraceDisjoint Fact Action) {es : List (Entry Fact Action)} (hes : ReachableE rules es)
  (hl : LinearE es)
include hd hes hl

/-- **The HSS's commits on one `K_seaf` with the SEAF are one step**: `K_seaf` names the fresh `RAND` of the
    `St_1_HSS` that the step consumes, which one step stored (`AKAOrigin.lean`). -/
theorem hss_kseaf_unique_seaf {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "HSS", pub "SEAF", pub "K_seaf", t⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.Commit a2 b2 ⟪pub "HSS", pub "SEAF", pub "K_seaf", t⟫))) :
    i = i2 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;> tag_simp hact
  have ht : t = KDF(KDF(⟪f3(σ.k, σ.RAND), f4(σ.k, σ.RAND)⟫, ⟪⟪pub "5G", σ.idSN⟫, xor(σ.Sqn, f5(σ.k, σ.RAND))⟫),
      ⟪pub "5G", σ.idSN⟫) := by rw [hact.2.2]; simp only [tuple_cons_of_free pair_free, tup1]
  have hstep1 := hstep
  clear hstep hact
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build hd es i2 _).1 h2
  obtain ⟨pre', r', σ', hs', hstep, rfl, rfl, hact'⟩ := user_action_origin hes hri' hmem'
  act_origin hact' <;> tag_simp hact'
  have e : t = KDF(KDF(⟪f3(σ'.k, σ'.RAND), f4(σ'.k, σ'.RAND)⟫,
      ⟪⟪pub "5G", σ'.idSN⟫, xor(σ'.Sqn, f5(σ'.k, σ'.RAND))⟫), ⟪pub "5G", σ'.idSN⟫) := by
    rw [hact'.2.2]; simp only [tuple_cons_of_free pair_free, tup1]
  rw [ht] at e
  have eR := kseaf_R e
  have hln : hs.length = 2 := by have := hstep1.checks.1; simpa [hss_receive_ac_send_aca] using this
  have hln' : hs'.length = 2 := by have := hstep.checks.1; simpa [hss_receive_ac_send_aca] using this
  match hs, hln, hstep1, hs', hln', hstep with
  | [u0, u1], _, h1', [v0, v1], _, h2' =>
    obtain ⟨-, hu⟩ := h1'.prem _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
    obtain ⟨-, hv⟩ := h2'.prem _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
    simp only [hss_receive_ac_send_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu hv
    rw [← eR] at hv
    obtain rfl := same_St_1_HSS_9 hes hl hu hv
    have hp := h1'.same_of_linear hl h2' (k := 0) (u := u0)
      (by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca, Prem.isLinear])
    omega

end Uniq

end LastInj

open LastInj in
/-- **`injectiveagreement_hss_seaf_kseaf_noChanRev`**, from the origins of stored facts: the SEAF of the `ac`
    that the HSS received ran on the HSS's `K_seaf` before the commit (the channels from the SEAF and from the
    HSS, or a reveal of a channel of a party honest at the commit), and the HSS's commits on one `K_seaf` are
    one step. -/
theorem injectiveagreement_hss_seaf_kseaf_noChanRev_proof : injectiveagreement_hss_seaf_kseaf_noChanRev := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr hlin _ a b t i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl : LinearE es := (linear_build hd es).1 hlin
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;> tag_simp hact
  obtain ⟨rfl, rfl, ht0⟩ := hact
  have ht : t = KDF(KDF(⟪f3(σ.k, σ.RAND), f4(σ.k, σ.RAND)⟫, ⟪⟪pub "5G", σ.idSN⟫, xor(σ.Sqn, f5(σ.k, σ.RAND))⟫),
      ⟪pub "5G", σ.idSN⟫) := by rw [ht0]; simp only [tuple_cons_of_free pair_free, tup1]
  clear ht0
  have hon : ∀ X, X = σ.idHN ∨ X = σ.idSN →
      ActionAt (build es) (pre.length + hss_receive_ac_send_aca.nFresh) (.user (Action.Honest X)) := by
    rintro X (rfl | rfl) <;>
      exact (actionAt_build hd es _ _).2 ⟨_, hri, by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca]⟩
  have huniq : ¬∃ a2 b2 i2, ActionAt (build es) i2
      (LAction.user (Action.Commit a2 b2 ⟪pub "HSS", pub "SEAF", pub "K_seaf", t⟫)) ∧
      ¬i2 = pre.length + hss_receive_ac_send_aca.nFresh := by
    rintro ⟨a2, b2, i2, hi2, hne⟩
    exact hne (hss_kseaf_unique_seaf hd hes hl hi hi2).symm
  -- the `ac` message the HSS received: through the channel from a SEAF, or injected
  obtain ⟨u1, hu1, hst1⟩ := hss_receive_ac_send_aca.premAt_1 hstep
  obtain ⟨p1, σ1, hs1, h1, rfl, e0, e1, e2⟩ := origin_RcvS hes hst1
  obtain ⟨u2, hu2, hst2⟩ := receive_secure.premAt_0 h1
  rw [e0, e1, e2] at hst2
  rcases origin_Sec hes hst2 with ⟨p3, σ3, hs3, h3, rfl, f0, f1, f2⟩ | ⟨p3, σ3, hs3, h3, rfl, f0, f1, f2⟩
  rotate_left
  · refine .inr ⟨σ.idSN, p3.length + secureChannel_compromised_in.nFresh,
      (actionAt_build hd es _ _).2 ⟨_, h3.event, ?_⟩, hon _ (.inr rfl)⟩
    rw [← f0]; simp [Rule.instAt, mkInstance, secureChannel_compromised_in]
  obtain ⟨u4, hu4, hst4⟩ := send_secure.premAt_0 h3
  rw [f0, f1, f2] at hst4
  rcases origin_SndS hes hst4 with ⟨p5, σ5, hs5, h5, rfl, g0, g1, e⟩ | ⟨p5, σ5, hs5, h5, rfl, g0, g1, e⟩ |
      ⟨p5, σ5, hs5, h5, rfl, g0, g1, e⟩ | ⟨p5, σ5, hs5, h5, rfl, g0, g1, e⟩ | ⟨p5, σ5, hs5, h5, rfl, g0, g1, e⟩
  all_goals try (exact absurd e (tag_ne (by decide)))
  -- the SEAF step that sent the `ac`: its `RES_star` is the HSS's `XRES_star`
  have eRES : σ5.RES_star = σ.XRES_star := by
    simp only [tuple_cons_of_free pair_free, tup1, node_eq', List.cons.injEq, and_true, true_and] at e
    exact e.1
  -- its `St_2_SEAF`, stored by the SEAF's `aia` step, which logged `Running`
  obtain ⟨v0, hv0, hstv⟩ := seaf_receive_authResp_send_ac.premAt_0 h5
  obtain ⟨p2, σ2, hs2, h2, rfl, -, k1, -, -, k4, k5, k6, k7⟩ := origin_St_2_SEAF hes hstv
  have hrun : ActionAt (build es) (p2.length + seaf_receive_aia_send_authReq.nFresh)
      (.user (Action.Running σ2.idSN σ2.idHN ⟪pub "HSS", pub "SEAF", pub "K_seaf", σ2.K_seaf⟫)) :=
    (actionAt_build hd es _ _).2 ⟨_, h2.event, by simp [Rule.instAt, mkInstance, seaf_receive_aia_send_authReq]⟩
  have hlt : p2.length + seaf_receive_aia_send_authReq.nFresh < pre.length + hss_receive_ac_send_aca.nFresh := by
    omega
  -- the `aia` that the SEAF received: from an HSS step, or injected
  obtain ⟨w1, hw1, hstw⟩ := seaf_receive_aia_send_authReq.premAt_1 h2
  obtain ⟨q1, τ1, hq1, g1', rfl, m0, m1, m2⟩ := origin_RcvS hes hstw
  obtain ⟨w2, hw2, hstw2⟩ := receive_secure.premAt_0 g1'
  rw [m0, m1, m2] at hstw2
  rcases origin_Sec hes hstw2 with ⟨q3, τ3, hq3, g3, rfl, n0, n1, n2⟩ | ⟨q3, τ3, hq3, g3, rfl, n0, n1, n2⟩
  rotate_left
  · refine .inr ⟨σ.idHN, q3.length + secureChannel_compromised_in.nFresh,
      (actionAt_build hd es _ _).2 ⟨_, g3.event, ?_⟩, hon _ (.inl rfl)⟩
    rw [← g1, ← k4, ← n0]; simp [Rule.instAt, mkInstance, secureChannel_compromised_in]
  obtain ⟨w4, hw4, hstw4⟩ := send_secure.premAt_0 g3
  rw [n0, n1, n2] at hstw4
  rcases origin_SndS hes hstw4 with ⟨q5, τ6, hq5, g6, rfl, -, -, e6⟩ | ⟨q5, τ6, hq5, g6, rfl, -, -, e6⟩ |
      ⟨q5, τ6, hq5, g6, rfl, -, -, e6⟩ | ⟨q5, τ6, hq5, g6, rfl, -, -, e6⟩ | ⟨q5, τ6, hq5, g6, rfl, -, -, e6⟩
  all_goals try (exact absurd e6 (tag_ne (by decide)))
  obtain ⟨eR6, eH6, eK6⟩ := aia_inj3 e6
  -- the HSS step's `XRES_star` is the SEAF's `RES_star` (`SHA256` is free)
  have eX := eH6.trans k6
  rw [hSHA, hSHA] at eX
  simp only [node_eq', List.cons.injEq, and_true, true_and] at eX
  -- the `St_1_HSS` that the commit consumed, stored by an HSS step
  obtain ⟨u0, hu0, hst0⟩ := hss_receive_ac_send_aca.premAt_0 hstep
  obtain ⟨p0, τ0, hs0, h0, rfl, -, -, -, -, c4, -, c6, c7, c8, c9, -, -⟩ := origin_St_1_HSS hes hst0
  have e60 := (eX.1.trans eRES).trans c8.symm
  simp only [hKDF, hf2, hf3, hf4, tuple_cons_of_free pair_free, tup1, node_eq', List.cons.injEq, and_true,
    true_and] at e60
  obtain ⟨⟨⟨ek, eR⟩, -⟩, esn, -, -⟩ := e60
  -- one HSS step per `RAND`: its counter is the commit's
  have hp := hss_receive_air_send_aia.unique_RAND hes hl g6 h0 eR
  have hi6 := congrArg RuleInstance.actions (g6.inst_eq h0 hp)
  simp only [Rule.instAt, mkInstance, hss_receive_air_send_aia, List.map_cons, List.cons.injEq,
    LAction.user.injEq, Action.Sqn_HSS_Invariance.injEq] at hi6
  have hSqn := hi6.1.2.2.1
  -- so the `K_seaf` that the SEAF ran on is the HSS's
  have hK : σ2.K_seaf = t := by
    rw [← eK6, ht, ← c6, ← c9, ← c4, ← c7, ← ek, ← eR, ← esn, ← hSqn, xor_comm' (add(pub "1", τ6.SqnHSS))]
  refine .inl ⟨_, ⟨?_, hlt⟩, huniq⟩
  rw [← hK, ← g0, ← k1, ← g1, ← k4]
  exact hrun

end «5G_aka»

/-
  Proof of `injectiveagreement_tran_ue_k_gnb` for
  `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy` using the shared Bob DyLean
  invariant (`HandoverXnKeyInv`) and origin lemmas (`HandoverXnAgreeOrigin`).
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXn
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnAgreeOrigin

open DY Tamarin
open Tamarin.Notation

namespace «5G_xn_handover»

open KeyInv

theorem injectiveagreement_tran_ue_k_gnb_proof : injectiveagreement_tran_ue_k_gnb := by
  rintro tr h hlin hrestr a b r i hi
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  have hi0 := hi
  rw [hes_eq, actionAt_build trace_disjoint] at hi0
  obtain ⟨ri, hri, hmem⟩ := hi0
  obtain ⟨u0, u1, u3, SRAN, CN, C, pdu, ncc, cid, hlin0, hu0, hu1, hu3, hHT, hHSRAN, hHS, -⟩ :=
    tran_commit_origin hes hri hmem
  rw [← hes_eq] at hHT hHSRAN hHS
  by_cases hrev : ∃ X data k, ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
      ActionAt trP.erase i (LAction.user (Action.Honest X))
  · exact .inr hrev
  -- Trace `St_1_TRAN` → `RcvS ho_req` → `Sec` → `SndS ho_req` → `St_1_SRAN` → `init_UE`/`init_next_handover`
  obtain ⟨ev_tr, ri_tr, r_ho, Co, hev_tr, hlin_tr, hr_ho, hu0_eq⟩ := st1tran_origin hes hu0
  obtain ⟨ev_rcv, ri_rcv, s_ho, hev_rcv, hlin_rcv, hs_ho, hr_ho_eq⟩ := rcvs_sec hes hr_ho
  rcases sec_src hes hs_ho with ⟨ev_snd, ri_snd, x_ho, hev_snd, hlin_snd, hx_ho, hs_ho_eq⟩ | ⟨⟨k0, hk0⟩, -⟩
  · obtain ⟨ps, rps, σps, hsps, ri_ps, v_sran, v_xn, Kg_s, NH_s, ncc0_s, hstps, -, -, hx_ho_eq,
      hev_ps, hlin_ps, hv_sran, hv_xn, hmode_s⟩ := ho_req_snd_origin hes hx_ho
    obtain ⟨q, rq, σq, hsq, K, S_init, CN_init, guti_init, K0_init, hstq, hrq, hKfr, hKg_s, rfl,
      hv_sran_eq, hpdu_q, hue_q⟩ := st1sran_origin hes hv_sran
    obtain ⟨-, hSb, -⟩ := pdu_args_eq hes hu1 hpdu_q
    subst hSb
    -- Extract `isFresh a`, `supiOk b trP`, and `seafOk b K trP` from stored facts
    have hst_xn : (trP.erase.at? v_xn : Option (StE Fact)) =
        some ⟨LFact.user (Fact.Xn SRAN a)⟩ := by
      rw [hes_eq, at?_build_st trace_disjoint, hv_xn]; rfl
    have hfT : isFresh a = true := (stored_inv hinv hst_xn).2.2.2.2.1
    have hst_ue : (trP.erase.at? (q.length + rq.nFresh + 1 + 6) : Option (StE Fact)) =
        some ⟨LFact.user (Fact.St_1_UE b guti_init K0_init K (KDF K b) Kg_s Kg_s (pub "0") SRAN)⟩ := by
      rw [hes_eq, at?_build_st trace_disjoint, hue_q]; rfl
    have hinv_ue := stored_inv hinv hst_ue
    have hsP : supiOk b trP := supiOk_later (Trace.prefix_le trP _) hinv_ue.1.1
    have hkP : seafOk b K trP := seafOk_later (Trace.prefix_le trP _) hinv_ue.1.2.1
    -- Determine `t` so `r = KDF t a` and `t` is either `K_gNB` or `NH_1`
    obtain ⟨t, ht, hr_eq⟩ : ∃ t,
        (t = KDF (KDF K b) MAX ∨ t = KDF (KDF K b) (KDF (KDF K b) MAX)) ∧ r = KDF t a := by
      rcases hmode_s with ⟨-, rfl, -⟩ | ⟨-, rfl, -, hineq⟩
      · exact ⟨Kg_s, .inl hKg_s, rfl⟩
      · rcases hrq with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · rw [← hes_eq] at hineq
          exact absurd rfl (hrestr.1 (pub "0") (pub "0") _ hineq)
        · exact ⟨KDF (KDF K b) Kg_s, .inr (by rw [hKg_s]), rfl⟩
    -- Any attacker knowledge of `r` contradicts `hrev`
    have not_r_pub : ∀ k, r.Publishable (trP.prefix k) → False := by
      intro k hrp
      have hrp' := lpub (Trace.prefix_le trP k) hrp
      have hcor : ((KDF t a).label trP).IsCorrupt trP.erase := by
        rw [← hr_eq]; exact hrp'.2 trP.erase (Trace.le_refl _) trivial
      rcases k_gnb_star_corrupt hinv hsP hkP hfT ht hcor with
        ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨⟨k', hk'⟩, -⟩ | ⟨_, k', hk'⟩ | ⟨k', hk'⟩
      · exact hrev ⟨b, _, k', hk', hHS⟩
      · exact hrev ⟨b, _, k', hk', hHS⟩
      · exact hrev ⟨b, _, k', hk', hHS⟩
      · exact hrev ⟨b, _, k', hk', hHS⟩
      · exact hrev ⟨a, _, k', hk', hHT⟩
    -- Analyze `In(senc("RRCReconfigurationComplete", r))`
    have hu3' : es[u3]? = some (.st (.In (node "senc" [pub "RRCReconfigurationComplete", r]))) := by
      rw [← esenc]; exact hu3
    obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu3'
    have hK : ActionAt trP.erase p0.length
        (LAction.K (node "senc" [pub "RRCReconfigurationComplete", r]) : LAction Action) := by
      rw [hes_eq, actionAt_build trace_disjoint]
      refine ⟨isendInst (node "senc" [pub "RRCReconfigurationComplete", r]), ?_, by simp [isendInst]⟩
      rw [getElem?_of_prefix hp0 (by simp)]
      simp
    obtain ⟨rk, hrk, hmk⟩ := hK
    have hkp : (node "senc" [pub "RRCReconfigurationComplete", r]).Publishable
        (trP.prefix p0.length) := Trace.eventInv_of_eventLoggedAt rk _ trP hinv hrk _ hmk
    rcases (senc_inv hkp).2 with ⟨-, hpk⟩ | ⟨-, hrp⟩
    · -- Honest `RRCReconfigurationComplete` gives `Running S' T' <"TRAN", "UE", <"K_gNB_star", r>>`
      obtain ⟨S', T', j, hj⟩ := hpk.2.1 rfl
      have hj' := actionAt_later (Trace.erase.mono _ _ (Trace.prefix_le trP p0.length)) hj
      have hj_es := hj'
      rw [hes_eq] at hj_es
      obtain ⟨K', hK'r⟩ := ue_running_tran_origin hes hj_es
      have hST : S' = b ∧ T' = a := by
        rcases hK'r with h1 | h1 <;> rcases ht with rfl | rfl
        · obtain ⟨h1a, hTa⟩ := kdf_inj (h1.symm.trans hr_eq)
          exact ⟨(kdf_inj (kdf_inj h1a).1).2, hTa⟩
        · obtain ⟨h1a, -⟩ := kdf_inj (h1.symm.trans hr_eq)
          exact (kdf_ne_pub (kdf_inj h1a).2.symm).elim
        · obtain ⟨h1a, -⟩ := kdf_inj (h1.symm.trans hr_eq)
          exact (kdf_ne_pub (kdf_inj h1a).2).elim
        · obtain ⟨h1a, hTa⟩ := kdf_inj (h1.symm.trans hr_eq)
          exact ⟨(kdf_inj (kdf_inj h1a).1).2, hTa⟩
      rw [hST.1, hST.2] at hj'
      refine .inl ⟨j, hj', ?_⟩
      -- Injectivity: another TRAN commit with the same `r` either uses an injected `ho_req`
      -- (revealing `r`, contradicting `not_r_pub`) or shares the linear chain from `St_1_SRAN`
      rintro ⟨a2, b2, i2, hi2, hne⟩
      rw [hes_eq, actionAt_build trace_disjoint] at hi2
      obtain ⟨ri2, hri2, hmem2⟩ := hi2
      obtain ⟨u0', _, _, SRAN2, _, _, pdu2, ncc2, cid2, hlin0', hu0', _, _, _, _, _, _⟩ :=
        tran_commit_origin hes hri2 hmem2
      obtain ⟨ev_tr', ri_tr', r_ho', Co', hev_tr', hlin_tr', hr_ho', hu0'_eq⟩ := st1tran_origin hes hu0'
      obtain ⟨ev_rcv', ri_rcv', s_ho', hev_rcv', hlin_rcv', hs_ho', hr_ho'_eq⟩ := rcvs_sec hes hr_ho'
      rcases sec_src hes hs_ho' with ⟨ev_snd', ri_snd', x_ho', hev_snd', hlin_snd', hx_ho', hs_ho'_eq⟩ | ⟨-, ⟨k1, hk1⟩⟩
      · obtain ⟨ps', rps', σps', hsps', ri_ps', v_sran', _, Kg_s', NH_s', _, hstps', _, _, hx_ho'_eq,
          hev_ps', hlin_ps', hv_sran', _, hmode_s'⟩ := ho_req_snd_origin hes hx_ho'
        obtain ⟨q', rq', σq', hsq', K2, S2, _, _, _, hstq', hrq', hK2fr, hKg_s', rfl, hv_sran'_eq, _, _⟩ :=
          st1sran_origin hes hv_sran'
        have hKK2 : K = K2 := by
          rcases hmode_s' with ⟨-, he, -⟩ | ⟨-, he, -, hineq'⟩
          · rw [hr_eq] at he
            have h1 := (kdf_inj he).1
            rcases ht with rfl | rfl
            · rw [hKg_s'] at h1
              exact (kdf_inj (kdf_inj h1).1).1
            · rw [hKg_s'] at h1
              exact (kdf_ne_pub (kdf_inj h1).2).elim
          · rcases hrq' with ⟨-, rfl⟩ | ⟨-, rfl⟩
            · rw [← hes_eq] at hineq'
              exact absurd rfl (hrestr.1 (pub "0") (pub "0") _ hineq')
            · rw [hr_eq] at he
              have h1 := (kdf_inj he).1
              rcases ht with rfl | rfl
              · rw [hKg_s'] at h1
                exact (kdf_ne_pub (kdf_inj h1).2.symm).elim
              · exact (kdf_inj (kdf_inj h1).1).1
        have hkn : 0 < rq.nFresh := by rcases hrq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        have hkn' : 0 < rq'.nFresh := by rcases hrq' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        obtain ⟨hql, rfl, -⟩ := hstq.fresh_unique rule_names_nodup hstq' hkn hkn'
          (hKfr.symm.trans (hKK2.trans hK2fr))
        have hv_eq : v_sran = v_sran' := by rw [hv_sran_eq, hv_sran'_eq, hql]
        subst hv_eq
        -- Step 1: linear `St_1_SRAN` → same `sran_snd_ho_req_*` event → same `SndS ho_req`
        obtain ⟨he_ps, -⟩ := hl _ _ 0 0 _ _ _ hev_ps hev_ps' hlin_ps hlin_ps'
        have hx_eq : x_ho = x_ho' := by rw [hx_ho_eq, hx_ho'_eq, he_ps]
        subst hx_eq
        -- Step 2: linear `SndS` → same `send_secure` event → same `Sec`
        obtain ⟨he_snd, -⟩ := hl _ _ 0 0 _ _ _ hev_snd hev_snd' hlin_snd hlin_snd'
        have hs_eq : s_ho = s_ho' := by rw [hs_ho_eq, hs_ho'_eq, he_snd]
        subst hs_eq
        -- Step 3: linear `Sec` → same `receive_secure` event → same `RcvS`
        obtain ⟨he_rcv, -⟩ := hl _ _ 0 0 _ _ _ hev_rcv hev_rcv' hlin_rcv hlin_rcv'
        have hr_eq' : r_ho = r_ho' := by rw [hr_ho_eq, hr_ho'_eq, he_rcv]
        subst hr_eq'
        -- Step 4: linear `RcvS` → same `tran_rcv_ho_req_snd_ack` event → same `St_1_TRAN`
        obtain ⟨he_tr, -⟩ := hl _ _ 1 1 _ _ _ hev_tr hev_tr' hlin_tr hlin_tr'
        have hu0_same : u0 = u0' := by rw [hu0_eq, hu0'_eq, he_tr]
        subst hu0_same
        -- Step 5: linear `St_1_TRAN` → same `tran_rcv_sn_status_transfer_and_ran_completion` event
        obtain ⟨h12, -⟩ := hl _ _ 0 0 _ _ _ hri hri2 hlin0 hlin0'
        exact hne h12.symm
      · -- Injected `ho_req` at `i2` exposes `r` to the attacker
        rw [← hes_eq] at hk1
        obtain ⟨rk1, hrk1, hmk1⟩ := hk1
        have hp1 : ⟪cid2, SRAN2, a2, ⟪pub "ho_req", a2, r, ncc2, Co', pdu2⟫⟫.Publishable
            (trP.prefix k1) := Trace.eventInv_of_eventLoggedAt rk1 _ trP hinv hrk1 _ hmk1
        have hp2 : ⟪pub "ho_req", a2, r, ncc2, Co', pdu2⟫.Publishable (trP.prefix k1) :=
          tuple_args_publishable sig_known rfl hp1 (by simp) _ (by simp)
        have hrp : r.Publishable (trP.prefix k1) :=
          tuple_args_publishable sig_known rfl hp2 (by simp) _ (by simp)
        exact not_r_pub k1 hrp
    · exact (not_r_pub p0.length hrp).elim
  · rw [← hes_eq] at hk0
    exact (hrev ⟨SRAN, _, k0, hk0, hHSRAN⟩).elim

end «5G_xn_handover»

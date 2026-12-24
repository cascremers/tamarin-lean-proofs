/-
  Proof of `injectiveagreement_tran_ue_k_gnb_star` for
  `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy` using the shared Bob DyLean
  invariant (`HandoverN2KeyInv`) and origin lemmas (`HandoverN2AgreeOrigin`).
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2AgreeOrigin

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

open KeyInv

theorem injectiveagreement_tran_ue_k_gnb_star_proof : injectiveagreement_tran_ue_k_gnb_star := by
  rintro tr h hlin - a b r i hi
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_n2_inv tr h
  have hi0 := hi
  rw [hes_eq, actionAt_build trace_disjoint] at hi0
  obtain ⟨ri, hri, hmem⟩ := hi0
  obtain ⟨u0, u2, u4, SRAN, CN, pdu, hlin0, hu0, hu2, hu4, hHT, hHSRAN, hHS, hHCN⟩ :=
    tran_commit_ue_origin hes hri hmem
  rw [← hes_eq] at hHT hHSRAN hHS hHCN
  by_cases hrev : ∃ X data k, ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
      ActionAt trP.erase i (LAction.user (Action.Honest X))
  · exact .inr hrev
  -- Trace `St_1_TRAN` → `RcvS ho_req` → `Sec` → `SndS ho_req` → `St_1_CN` → `init_UE`/`init_next_handover`
  obtain ⟨ev_tr, ri_tr, r_ho, cid_ho, CN_ho, NH_ho, ncc_ho, NASC_ho, s2ttc_ho,
      hev_tr, hlin_tr, hr_ho, hr_eq, hfT, hu0_eq⟩ := st1tran_origin hes hu0
  obtain ⟨ev_rcv, ri_rcv, s_ho, hev_rcv, hlin_rcv, hs_ho, hr_ho_eq⟩ := rcvs_sec hes hr_ho
  rcases sec_src hes hs_ho with ⟨ev_snd, ri_snd, x_ho, hev_snd, hlin_snd, hx_ho, hs_ho_eq⟩ | ⟨-, ⟨k0, hk0⟩, -⟩
  · obtain ⟨pf, rf, σf, hsf, ri_f, u1_cn, updu_f, K, Kamf0, SRAN_f, NH0, ncc0, HN_f, S_f,
        hstf, hev_f, hlin_f, hu1_cn, hupdu_f, hmode_f⟩ := ho_req_cn_snd_origin hes hx_ho
    obtain ⟨p, rp, σp, hsp, S_init, guti_init, K0_init, hstp, hsrcp, hKfr, rfl, rfl, rfl,
        hu1_eq, hpdu_p, hue_p⟩ := st1cn_origin hes hu1_cn
    obtain ⟨hCN_eq, hSb, -⟩ := pdu_args_eq hes hu2 hpdu_p
    subst hCN_eq; subst hSb
    have hst_ue : (trP.erase.at? (p.length + rp.nFresh + 1 + 6) : Option (StE Fact)) =
        some ⟨LFact.user (Fact.St_1_UE b guti_init K0_init K (KDF K b) (KDF (KDF K b) MAX)
          (KDF (KDF K b) MAX) (pub "0") SRAN_f CN HN_f)⟩ := by
      rw [hes_eq, at?_build_st trace_disjoint, hue_p]; rfl
    have hinv_ue := stored_inv hinv hst_ue
    have hsP : supiOk b trP := supiOk_later (Trace.prefix_le trP _) hinv_ue.1
    have hkP : seafOk b K trP := seafOk_later (Trace.prefix_le trP _) hinv_ue.2.1
    obtain ⟨q, hqt⟩ : ∃ q,
        (q = KDF K b ∧ NH_ho = KDF q (KDF q (KDF q MAX))) ∨
        (q = KDF (KDF K b) K01 ∧ NH_ho = KDF q MAX) := by
      rcases hmode_f with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
      · exact ⟨KDF K b, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨KDF (KDF K b) K01, .inr ⟨rfl, rfl⟩⟩
    -- Any attacker knowledge of `r` contradicts `hrev`
    have not_r_pub : ∀ k, r.Publishable (trP.prefix k) → False := by
      intro k hrp
      have hrp' := lpub (Trace.prefix_le trP k) hrp
      have hcor : ((KDF NH_ho a).label trP).IsCorrupt trP.erase := by
        rw [← hr_eq]; exact hrp'.2 trP.erase (Trace.le_refl _) trivial
      rcases k_gnb_star_corrupt hinv hsP hkP hfT hqt hcor with
        ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨⟨k', hk'⟩, -⟩ | ⟨k', hk'⟩ | ⟨C', huc, ⟨k', hk'⟩⟩
      · exact hrev ⟨b, _, k', hk', hHS⟩
      · exact hrev ⟨b, _, k', hk', hHS⟩
      · exact hrev ⟨b, _, k', hk', hHS⟩
      · exact hrev ⟨b, _, k', hk', hHS⟩
      · exact hrev ⟨b, _, k', hk', hHS⟩
      · obtain ⟨j_c, p_c, R_c, hj_c⟩ := huc
        rw [hes_eq] at hj_c
        obtain ⟨k1, P1, hk1⟩ := ue_of_createPdu hes hj_c
        obtain ⟨k2, P2, hk2⟩ := ue_of_pdu hes u2 _ _ hu2
        have hCeq : C' = CN := ue_fact_cn_unique hes hk1 hk2
        subst hCeq
        exact hrev ⟨C', _, k', hk', hHCN⟩
    -- Analyze `In senc("handover_confirm", r)`
    have hu4' : es[u4]? = some (.st (.In (node "senc" [pub "handover_confirm", r]))) := by
      rw [← esenc]; exact hu4
    obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu4'
    have hK : ActionAt trP.erase p0.length
        (LAction.K (node "senc" [pub "handover_confirm", r]) : LAction Action) := by
      rw [hes_eq, actionAt_build trace_disjoint]
      refine ⟨isendInst (node "senc" [pub "handover_confirm", r]), ?_, by simp [isendInst]⟩
      rw [getElem?_of_prefix hp0 (by simp)]; simp
    obtain ⟨rk, hrk, hmk⟩ := hK
    have hkp : (node "senc" [pub "handover_confirm", r]).Publishable (trP.prefix p0.length) :=
      Trace.eventInv_of_eventLoggedAt rk _ trP hinv hrk _ hmk
    rcases (senc_inv hkp).2 with ⟨-, hpk⟩ | ⟨-, hrp⟩
    · -- Honest `handover_confirm` gives `Running(S', T', <"TRAN", "UE", <"K_gNB_star", r>>)`
      obtain ⟨S', T', j, hj⟩ := hpk.2.1 rfl
      have hj' := actionAt_later (Trace.erase.mono _ _ (Trace.prefix_le trP p0.length)) hj
      have hj_es := hj'
      rw [hes_eq] at hj_es
      obtain ⟨K', hK'r⟩ := ue_running_tran_origin hes hj_es
      have hST : S' = b ∧ T' = a := by
        rcases hK'r with h1 | h1 <;> rcases hqt with ⟨rfl, hnh⟩ | ⟨rfl, hnh⟩
        · rw [hnh] at hr_eq
          obtain ⟨h1a, hTa⟩ := kdf_inj (h1.symm.trans hr_eq)
          exact ⟨(kdf_inj (kdf_inj h1a).1).2, hTa⟩
        · rw [hnh] at hr_eq
          obtain ⟨h1a, -⟩ := kdf_inj (h1.symm.trans hr_eq)
          exact (kdf_ne_pub (kdf_inj h1a).2).elim
        · rw [hnh] at hr_eq
          obtain ⟨h1a, -⟩ := kdf_inj (h1.symm.trans hr_eq)
          exact (kdf_ne_pub (kdf_inj h1a).2.symm).elim
        · rw [hnh] at hr_eq
          obtain ⟨h1a, hTa⟩ := kdf_inj (h1.symm.trans hr_eq)
          exact ⟨(kdf_inj (kdf_inj (kdf_inj h1a).1).1).2, hTa⟩
      rw [hST.1, hST.2] at hj'
      refine .inl ⟨j, hj', ?_⟩
      -- Injectivity: another TRAN commit with the same `r` either uses an injected `ho_req`
      -- (exposing `NH2` and `a2`, hence `r = KDF NH2 a2`, contradicting `not_r_pub`)
      -- or shares the 5-step linear chain from `St_1_CN`
      rintro ⟨a2, b2, i2, hi2, hne⟩
      rw [hes_eq, actionAt_build trace_disjoint] at hi2
      obtain ⟨ri2, hri2, hmem2⟩ := hi2
      obtain ⟨u0', _, _, _, _, pdu2, hlin0', hu0', -, -, -, -, -, -⟩ :=
        tran_commit_ue_origin hes hri2 hmem2
      obtain ⟨ev_tr', ri_tr', r_ho', cid2, CN2, NH2, ncc2, NASC2, s2ttc2,
          hev_tr', hlin_tr', hr_ho', hr2_eq, -, hu0'_eq⟩ := st1tran_origin hes hu0'
      obtain ⟨ev_rcv', ri_rcv', s_ho', hev_rcv', hlin_rcv', hs_ho', hr_ho'_eq⟩ := rcvs_sec hes hr_ho'
      rcases sec_src hes hs_ho' with
          ⟨ev_snd', ri_snd', x_ho', hev_snd', hlin_snd', hx_ho', hs_ho'_eq⟩ | ⟨-, -, ⟨k1, hk1⟩⟩
      · obtain ⟨pf', rf', σf', hsf', ri_f', u1_cn', _, K2, Kamf0', _, NH0', _, _, _,
            hstf', hev_f', hlin_f', hu1_cn', -, hmode_f'⟩ := ho_req_cn_snd_origin hes hx_ho'
        obtain ⟨p', rp', σp', hsp', S2, _, _, hstp', hsrcp', hK2fr, rfl, rfl, rfl,
            hu1'_eq, -, -⟩ := st1cn_origin hes hu1_cn'
        have hnh_eq : NH_ho = NH2 := (kdf_inj (hr_eq.symm.trans hr2_eq)).1
        have hKK2 : K = K2 := by
          rcases hqt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hmode_f' with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
          · exact (kdf_inj (kdf_inj hnh_eq).1).1
          · exact (kdf_ne_pub (kdf_inj hnh_eq).2).elim
          · exact (kdf_ne_pub (kdf_inj hnh_eq).2.symm).elim
          · exact (kdf_inj (kdf_inj (kdf_inj hnh_eq).1).1).1
        have hn1 : 0 < rp.nFresh := by rcases hsrcp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        have hn2 : 0 < rp'.nFresh := by rcases hsrcp' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        obtain ⟨hpl, rfl, -⟩ := hstp.fresh_unique rule_names_nodup hstp' hn1 hn2
          (hKfr.symm.trans (hKK2.trans hK2fr))
        have hu1_same : u1_cn = u1_cn' := by rw [hu1_eq, hu1'_eq, hpl]
        subst hu1_same
        -- Step 1: linear `St_1_CN` → same `cn_fwd_ho_req_hkd_*` event → same `SndS ho_req`
        obtain ⟨he_f, -⟩ := hl _ _ 0 0 u1_cn _ _ hev_f hev_f' hlin_f hlin_f'
        have hx_eq : x_ho = x_ho' := by
          rcases hmode_f with ⟨-, hx1, -, rfl⟩ | ⟨-, hx1, -, rfl⟩ <;>
            rcases hmode_f' with ⟨-, hx2, -, rfl⟩ | ⟨-, hx2, -, rfl⟩
          · omega
          · exact (kdf_ne_pub (kdf_inj hnh_eq).2).elim
          · exact (kdf_ne_pub (kdf_inj hnh_eq).2.symm).elim
          · omega
        subst hx_eq
        -- Step 2: linear `SndS` → same `send_secure` event → same `Sec`
        obtain ⟨he_snd, -⟩ := hl _ _ 0 0 x_ho _ _ hev_snd hev_snd' hlin_snd hlin_snd'
        have hs_eq : s_ho = s_ho' := by rw [hs_ho_eq, hs_ho'_eq, he_snd]
        subst hs_eq
        -- Step 3: linear `Sec` → same `receive_secure` event → same `RcvS`
        obtain ⟨he_rcv, -⟩ := hl _ _ 0 0 s_ho _ _ hev_rcv hev_rcv' hlin_rcv hlin_rcv'
        have hr_same : r_ho = r_ho' := by rw [hr_ho_eq, hr_ho'_eq, he_rcv]
        subst hr_same
        -- Step 4: linear `RcvS` → same `tran_rcv_ho_req_snd_ack` event → same `St_1_TRAN`
        obtain ⟨he_tr, -⟩ := hl _ _ 1 1 r_ho _ _ hev_tr hev_tr' hlin_tr hlin_tr'
        have hu0_same : u0 = u0' := by rw [hu0_eq, hu0'_eq, he_tr]
        subst hu0_same
        -- Step 5: linear `St_1_TRAN` → same commit event
        obtain ⟨h12, -⟩ := hl _ _ 0 0 u0 _ _ hri hri2 hlin0 hlin0'
        exact hne h12.symm
      · -- Injected `ho_req` at `i2` exposes `a2` and `NH2`, hence `r = KDF NH2 a2`
        rw [← hes_eq] at hk1
        obtain ⟨rk1, hrk1, hmk1⟩ := hk1
        have hp1 : ⟪cid2, CN2, a2, ⟪pub "ho_req", NH2, ncc2, NASC2, s2ttc2, pdu2⟫⟫.Publishable
            (trP.prefix k1) := Trace.eventInv_of_eventLoggedAt rk1 _ trP hinv hrk1 _ hmk1
        have ha2 : a2.Publishable (trP.prefix k1) :=
          tuple_args_publishable sig_known rfl hp1 (by simp) _ (by simp)
        have hmsg2 : ⟪pub "ho_req", NH2, ncc2, NASC2, s2ttc2, pdu2⟫.Publishable (trP.prefix k1) :=
          tuple_args_publishable sig_known rfl hp1 (by simp) _ (by simp)
        have hNH2 : NH2.Publishable (trP.prefix k1) :=
          tuple_args_publishable sig_known rfl hmsg2 (by simp) _ (by simp)
        have hrp : (KDF NH2 a2).Publishable (trP.prefix k1) :=
          app_publishable sig_known _ _ (by simp [hNH2, ha2])
        rw [← hr2_eq] at hrp
        exact not_r_pub k1 hrp
    · exact (not_r_pub p0.length hrp).elim
  · rw [← hes_eq] at hk0
    exact (hrev ⟨a, _, k0, hk0, hHT⟩).elim

end «5G_n2_handover»

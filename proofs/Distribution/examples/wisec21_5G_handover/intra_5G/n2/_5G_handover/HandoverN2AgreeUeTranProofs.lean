/-
  Proof of `injectiveagreement_ue_tran_k_gnb_star` for
  `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy` using the shared Bob DyLean
  invariant (`HandoverN2KeyInv`) and origin lemmas (`HandoverN2AgreeOrigin`).
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2AgreeOrigin

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

open KeyInv

theorem injectiveagreement_ue_tran_k_gnb_star_proof : injectiveagreement_ue_tran_k_gnb_star := by
  rintro tr h hlin - a b r i hi
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_n2_inv tr h
  have hi0 := hi
  rw [hes_eq, actionAt_build trace_disjoint] at hi0
  obtain ⟨ri, hri, hmem⟩ := hi0
  obtain ⟨u0, u2, guti, K0, K, Kamf, Kg, NH, ncc, SRAN, CN, HN, flag, nccIn,
      hlin0, hu0, hu2, hHT, hHSRAN, hHS, hHCN, hmode⟩ := ue_commit_tran_origin hes hri hmem
  rw [← hes_eq] at hHT hHSRAN hHS hHCN
  obtain ⟨p, rp, σp, hsp, hstp, hrp, hKfr, rfl, rfl, rfl, rfl, hu0_eq⟩ := st1ue_origin hes hu0
  have hst_ue : (trP.erase.at? u0 : Option (StE Fact)) =
      some ⟨LFact.user (Fact.St_1_UE a guti K0 K (KDF K a) (KDF (KDF K a) MAX)
        (KDF (KDF K a) MAX) (pub "0") SRAN CN HN)⟩ := by
    rw [hes_eq, at?_build_st trace_disjoint, hu0]; rfl
  have hinv_ue := stored_inv hinv hst_ue
  have hsP : supiOk a trP := supiOk_later (Trace.prefix_le trP u0) hinv_ue.1
  have hkP : seafOk a K trP := seafOk_later (Trace.prefix_le trP u0) hinv_ue.2.1
  by_cases hrev : ∃ X data k, ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
      ActionAt trP.erase i (LAction.user (Action.Honest X))
  · exact .inr hrev
  have hu2' : es[u2]? = some (.st (.In (node "senc"
      [⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", b⟫⟫, KDF (KDF K a) MAX]))) := by
    rw [← esenc]; exact hu2
  obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu2'
  have hK : ActionAt trP.erase p0.length
      (LAction.K (node "senc" [⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", b⟫⟫,
        KDF (KDF K a) MAX]) : LAction Action) := by
    rw [hes_eq, actionAt_build trace_disjoint]
    refine ⟨isendInst (node "senc" [⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", b⟫⟫,
      KDF (KDF K a) MAX]), ?_, by simp [isendInst]⟩
    rw [getElem?_of_prefix hp0 (by simp)]; simp
  obtain ⟨rk, hrk, hmk⟩ := hK
  have hkp : (node "senc" [⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", b⟫⟫,
      KDF (KDF K a) MAX]).Publishable (trP.prefix p0.length) :=
    Trace.eventInv_of_eventLoggedAt rk _ trP hinv hrk _ hmk
  rcases (senc_inv hkp).2 with ⟨-, hpk⟩ | ⟨-, hkgp⟩
  · -- Honest `ho_cmd` → `St_2_SRAN` → `St_1_SRAN` & `RcvS ho_cmd` → `St_3_CN` → `RcvS ho_req_ack`
    -- → `tran_rcv_ho_req_snd_ack` (Running) → `RcvS ho_req` → `cn_fwd_ho_req_hkd_*` → `St_1_CN`
    obtain ⟨i1, i2, S_sran, pdu_sran, cid_s, C_s, t2stc, hi1, hi2⟩ :=
      sranFwdHoCmd_later (Trace.erase.mono _ _ (Trace.prefix_le trP p0.length)) (hpk.1 nccIn flag b rfl)
    rw [hes_eq] at hi1 hi2
    have hst2 : es[i1]? = some (.st (.user (Fact.St_2_SRAN S_sran (KDF (KDF K a) MAX) b pdu_sran))) :=
      es_of_at hi1
    have hrcv : es[i2]? = some (.st (.user (Fact.RcvS cid_s C_s S_sran
        ⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, t2stc, pdu_sran⟫))) := es_of_at hi2
    obtain ⟨v_sran, hv_sran⟩ := st2sran_origin hes hst2
    obtain ⟨ps, rs, σs, hss, K_s, S_init, CN_init, guti_s, K0_s, HN_s, hsts, hrs, hKsfr, hKg_eq,
        hv_sran_eq, hpdu_s, hue_s, hcn_s⟩ := st1sran_origin hes hv_sran
    have h1 := (kdf_inj hKg_eq).1
    obtain ⟨rfl, rfl⟩ := kdf_inj h1
    have hn1 : 0 < rp.nFresh := by rcases hrp with rfl | rfl <;> decide
    have hn2 : 0 < rs.nFresh := by rcases hrs with rfl | rfl <;> decide
    obtain ⟨hpl, rfl, -⟩ := hstp.fresh_unique rule_names_nodup hsts hn1 hn2 (hKfr.symm.trans hKsfr)
    have hSR_CN : S_sran = SRAN ∧ CN_init = CN := by
      rw [← hpl, ← hu0_eq, hu0] at hue_s
      simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.St_1_UE.injEq] at hue_s
      exact ⟨hue_s.2.2.2.2.2.2.2.2.1.symm, hue_s.2.2.2.2.2.2.2.2.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := hSR_CN
    rcases rcvs_origin hes hrcv with ⟨x_cmd, hx_cmd⟩ | ⟨-, ⟨k0, hk0⟩, -⟩
    · obtain ⟨u3, _, K_c, Kamf_c, Ks_c, T_c, pduT_c, NH_c, HN_c, _, hu3, -, -⟩ := ho_cmd_snd_origin hes hx_cmd
      obtain ⟨u2_cn, ur_ack, cid_ack, -, hu2_cn, hur_ack⟩ := st3cn_origin hes hu3
      obtain ⟨_, _, _, _, u1_cn, _, _, _, _, _, _, _, _, _, _, hu1_cn, -, -, -, -⟩ := st2cn_origin hes hu2_cn
      obtain ⟨_, _, _, _, _, _, hvm1, hvm2⟩ := st1sran_st1cn_same_step hes hl hv_sran hu1_cn
      have hu1_eq : u1_cn = ps.length + rp.nFresh + 1 + 7 := by omega
      rw [hu1_eq, hcn_s] at hu1_cn
      simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.St_1_CN.injEq] at hu1_cn
      obtain ⟨hCN_eq, -, -, -, hT_eq, -, -, -, -⟩ := hu1_cn
      subst hCN_eq; subst hT_eq
      rcases rcvs_origin hes hur_ack with ⟨x_ack, hx_ack⟩ | ⟨⟨k1, hk1⟩, -, -⟩
      · obtain ⟨updu_tr, ur_req, NH_tr, S_tr, SRAN_tr, s2ttc_tr, j_run, hupdu_tr, hur_req, hj_run⟩ :=
          ho_req_ack_snd_origin hes hx_ack
        obtain ⟨-, hSa, -⟩ := pdu_args_eq hes hpdu_s hupdu_tr
        subst hSa
        rcases rcvs_origin hes hur_req with ⟨x_req, hx_req⟩ | ⟨-, ⟨k2, hk2⟩, -⟩
        · obtain ⟨_, _, _, _, _, u1_req, _, _, Kamf0_r, _, NH0_r, _, _, _, _, _, _, hu1_req, -, hmode_r⟩ :=
            ho_req_cn_snd_origin hes hx_req
          obtain ⟨_, _, _, _, _, _, hvm1', hvm2'⟩ := st1sran_st1cn_same_step hes hl hv_sran hu1_req
          have hu1r_eq : u1_req = ps.length + rp.nFresh + 1 + 7 := by omega
          rw [hu1r_eq, hcn_s] at hu1_req
          simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.St_1_CN.injEq] at hu1_req
          obtain ⟨-, -, hKamf0_r, -, -, -, hNH0_r, -, -⟩ := hu1_req
          have hr_eq : KDF NH_tr b = r := by
            rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hmode_r with ⟨-, -, -, rfl⟩ | ⟨-, -, hN, -⟩
              · rw [← hKamf0_r, ← hNH0_r]
              · exact absurd (pair_inj' hN).2 (pub_ne (by decide))
            · rcases hmode_r with ⟨-, -, hN, -⟩ | ⟨-, -, -, rfl⟩
              · exact absurd (pair_inj' hN).2 (pub_ne (by decide))
              · rw [← hKamf0_r]
          rw [hr_eq, ← hes_eq] at hj_run
          refine .inl ⟨j_run, hj_run, ?_⟩
          -- Injectivity: `r` determines `K` → same `init_UE`/`init_next_handover` step → same `St_1_UE`
          rintro ⟨a2, b2, i2, hi2', hne⟩
          rw [hes_eq, actionAt_build trace_disjoint] at hi2'
          obtain ⟨ri2, hri2, hmem2⟩ := hi2'
          obtain ⟨u0', _, _, _, K2, _, _, _, _, _, _, _, _, _, hlin0', hu0', -, -, -, -, -, hmode2⟩ :=
            ue_commit_tran_origin hes hri2 hmem2
          obtain ⟨p2, rp2, σp2, hsp2, hstp2, hrp2, hK2fr, rfl, rfl, rfl, rfl, hu0'_eq⟩ := st1ue_origin hes hu0'
          have hKK2 : K = K2 := by
            rcases hmode with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hmode2 with ⟨-, hr2⟩ | ⟨-, hr2⟩
            · exact (kdf_inj (kdf_inj (kdf_inj hr2).1).1).1
            · exact (kdf_ne_pub (kdf_inj (kdf_inj hr2).1).2).elim
            · exact (kdf_ne_pub (kdf_inj (kdf_inj hr2).1).2.symm).elim
            · exact (kdf_inj (kdf_inj (kdf_inj (kdf_inj hr2).1).1).1).1
          have hn3 : 0 < rp2.nFresh := by rcases hrp2 with rfl | rfl <;> decide
          obtain ⟨hpl2, rfl, -⟩ := hstp.fresh_unique rule_names_nodup hstp2 hn1 hn3
            (hKfr.symm.trans (hKK2.trans hK2fr))
          have hu0_same : u0 = u0' := by rw [hu0_eq, hu0'_eq, hpl2]
          subst hu0_same
          obtain ⟨h12, -⟩ := hl _ _ 0 0 u0 _ _ hri hri2 hlin0 hlin0'
          exact hne h12.symm
        · rw [← hes_eq] at hk2
          exact (hrev ⟨b, _, k2, hk2, hHT⟩).elim
      · rw [← hes_eq] at hk1
        exact (hrev ⟨b, _, k1, hk1, hHT⟩).elim
    · rw [← hes_eq] at hk0
      exact (hrev ⟨S_sran, _, k0, hk0, hHSRAN⟩).elim
  · have hkgp' := lpub (Trace.prefix_le trP p0.length) hkgp
    have hcor : ((KDF (KDF K a) MAX).label trP).IsCorrupt trP.erase :=
      hkgp'.2 trP.erase (Trace.le_refl _) trivial
    rcases k_gnb0_corrupt hinv hsP hkP hcor with ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨⟨k', hk'⟩, -⟩
    · exact (hrev ⟨a, _, k', hk', hHS⟩).elim
    · exact (hrev ⟨a, _, k', hk', hHS⟩).elim
    · exact (hrev ⟨a, _, k', hk', hHS⟩).elim

end «5G_n2_handover»

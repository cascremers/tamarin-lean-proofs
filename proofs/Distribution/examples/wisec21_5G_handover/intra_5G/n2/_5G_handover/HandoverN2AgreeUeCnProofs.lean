/-
  Proof of `injectiveagreement_ue_cn_k_amf` for
  `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy` using the shared Bob DyLean
  invariant (`HandoverN2KeyInv`) and origin lemmas (`HandoverN2AgreeOrigin`).
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2AgreeOrigin

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

open KeyInv

theorem injectiveagreement_ue_cn_k_amf_proof : injectiveagreement_ue_cn_k_amf := by
  rintro tr h hlin - a b q i hi
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_n2_inv tr h
  have hi0 := hi
  rw [hes_eq, actionAt_build trace_disjoint] at hi0
  obtain ⟨ri, hri, hmem⟩ := hi0
  obtain ⟨u0, u2, guti, K0, K, Kamf, Kg, NH, ncc, SRAN, HN, T, flag, nccIn,
      hlin0, hu0, hu2, -, hHSRAN, hHS, -, hmode⟩ := ue_commit_cn_origin hes hri hmem
  rw [← hes_eq] at hHSRAN hHS
  obtain ⟨p, rp, σp, hsp, hstp, hrp, hKfr, rfl, rfl, rfl, rfl, hu0_eq⟩ := st1ue_origin hes hu0
  have hst_ue : (trP.erase.at? u0 : Option (StE Fact)) =
      some ⟨LFact.user (Fact.St_1_UE a guti K0 K (KDF K a) (KDF (KDF K a) MAX) (KDF (KDF K a) MAX) (pub "0") SRAN b HN)⟩ := by
    rw [hes_eq, at?_build_st trace_disjoint, hu0]; rfl
  have hinv_ue := stored_inv hinv hst_ue
  have hsP : supiOk a trP := supiOk_later (Trace.prefix_le trP u0) hinv_ue.1
  have hkP : seafOk a K trP := seafOk_later (Trace.prefix_le trP u0) hinv_ue.2.1
  by_cases hrev : ∃ X data k, ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
      ActionAt trP.erase i (LAction.user (Action.Honest X))
  · exact .inr hrev
  have hu2' : es[u2]? = some (.st (.In (node "senc"
      [⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", T⟫⟫, KDF (KDF K a) MAX]))) := by
    rw [← esenc]; exact hu2
  obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu2'
  have hK : ActionAt trP.erase p0.length
      (LAction.K (node "senc" [⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", T⟫⟫,
        KDF (KDF K a) MAX]) : LAction Action) := by
    rw [hes_eq, actionAt_build trace_disjoint]
    refine ⟨isendInst (node "senc" [⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", T⟫⟫,
      KDF (KDF K a) MAX]), ?_, by simp [isendInst]⟩
    rw [getElem?_of_prefix hp0 (by simp)]; simp
  obtain ⟨rk, hrk, hmk⟩ := hK
  have hkp : (node "senc" [⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", T⟫⟫,
      KDF (KDF K a) MAX]).Publishable (trP.prefix p0.length) :=
    Trace.eventInv_of_eventLoggedAt rk _ trP hinv hrk _ hmk
  rcases (senc_inv hkp).2 with ⟨-, hpk⟩ | ⟨-, hkgp⟩
  · -- Honest `ho_cmd` came from `sran_fwd_ho_cmd_snd_uplink_ran_status_transfer`
    obtain ⟨i1, i2, S_sran, pdu_sran, cid_s, C_s, t2stc, hi1, hi2⟩ :=
      sranFwdHoCmd_later (Trace.erase.mono _ _ (Trace.prefix_le trP p0.length)) (hpk.1 nccIn flag T rfl)
    rw [hes_eq] at hi1 hi2
    have hst2 : es[i1]? = some (.st (.user (Fact.St_2_SRAN S_sran (KDF (KDF K a) MAX) T pdu_sran))) :=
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
    have hSR_CN : S_sran = SRAN ∧ CN_init = b := by
      rw [← hpl, ← hu0_eq, hu0] at hue_s
      simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.St_1_UE.injEq] at hue_s
      exact ⟨hue_s.2.2.2.2.2.2.2.2.1.symm, hue_s.2.2.2.2.2.2.2.2.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := hSR_CN
    rcases rcvs_origin hes hrcv with ⟨x_cmd, hx_cmd⟩ | ⟨-, ⟨k0, hk0⟩, -⟩
    · obtain ⟨u3, _, K_c, Kamf_c, Ks_c, T_c, pduT_c, NH_c, HN_c, _, hu3, -, -⟩ := ho_cmd_snd_origin hes hx_cmd
      obtain ⟨u2_cn, _, _, -, hu2_cn, -⟩ := st3cn_origin hes hu3
      obtain ⟨pf, rf, σf, hsf, u1_cn, updu_f, _, Kamf0_c, NH0_c, ncc0_c, S_f, _, _, _, _, hu1_cn,
          hupdu_f, -, hrun, hmode_f⟩ := st2cn_origin hes hu2_cn
      obtain ⟨hCs, hSf, -⟩ := pdu_args_eq hes hpdu_s hupdu_f
      subst hCs; subst hSf
      obtain ⟨pm, rm, _, _, _, _, hvm1, hvm2⟩ := st1sran_st1cn_same_step hes hl hv_sran hu1_cn
      have hu1_eq : u1_cn = ps.length + rp.nFresh + 1 + 7 := by omega
      rw [hu1_eq, hcn_s] at hu1_cn
      simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.St_1_CN.injEq] at hu1_cn
      obtain ⟨-, -, hKamf0_eq, -, -, -, -, -, -⟩ := hu1_cn
      have hq_eq : Kamf_c = q := by
        rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hmode_f with ⟨-, -, rfl, -⟩ | ⟨-, hN, -, -⟩
          · exact hKamf0_eq.symm
          · exact absurd (pair_inj' hN).2 (pub_ne (by decide))
        · rcases hmode_f with ⟨-, hN, -, -⟩ | ⟨-, -, rfl, -⟩
          · exact absurd (pair_inj' hN).2 (pub_ne (by decide))
          · rw [← hKamf0_eq]
      rw [hq_eq, ← hes_eq] at hrun
      refine .inl ⟨pf.length + rf.nFresh, hrun, ?_⟩
      -- Injectivity: `St_1_UE` at `linear[0]` uniquely determines the commit step
      rintro ⟨a2, b2, i2, hi2', hne⟩
      rw [hes_eq, actionAt_build trace_disjoint] at hi2'
      obtain ⟨ri2, hri2, hmem2⟩ := hi2'
      obtain ⟨u0', _, guti2, K02, K2, Kamf2, Kg2, NH2, ncc2, SRAN2, HN2, _, _, _, hlin0', hu0', -, -, -, -, -, hmode2⟩ :=
        ue_commit_cn_origin hes hri2 hmem2
      obtain ⟨p2, rp2, σp2, hsp2, hstp2, hrp2, hK2fr, rfl, rfl, rfl, rfl, hu0'_eq⟩ := st1ue_origin hes hu0'
      have hst_ue2 : (trP.erase.at? u0' : Option (StE Fact)) =
          some ⟨LFact.user (Fact.St_1_UE a2 guti2 K02 K2 (KDF K2 a2) (KDF (KDF K2 a2) MAX)
            (KDF (KDF K2 a2) MAX) (pub "0") SRAN2 b2 HN2)⟩ := by
        rw [hes_eq, at?_build_st trace_disjoint, hu0']; rfl
      have hk2f : isFresh K2 = true := (stored_inv hinv hst_ue2).2.1.1
      have hKK2 : K = K2 := by
        rcases hmode with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hmode2 with ⟨-, hq2⟩ | ⟨-, hq2⟩
        · exact (kdf_inj hq2).1
        · exact absurd (kdf_inj hq2).1 (fresh_ne_kdf hkP.1)
        · exact absurd (kdf_inj hq2).1 (fresh_ne_kdf hk2f |>.symm)
        · exact (kdf_inj (kdf_inj hq2).1).1
      have hn3 : 0 < rp2.nFresh := by rcases hrp2 with rfl | rfl <;> decide
      obtain ⟨hpl2, rfl, -⟩ := hstp.fresh_unique rule_names_nodup hstp2 hn1 hn3
        (hKfr.symm.trans (hKK2.trans hK2fr))
      have hu0_same : u0 = u0' := by rw [hu0_eq, hu0'_eq, hpl2]
      subst hu0_same
      obtain ⟨h12, -⟩ := hl _ _ 0 0 u0 _ _ hri hri2 hlin0 hlin0'
      exact hne h12.symm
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

/-
  Proof of `injectiveagreement_ue_tran_k_gnb` for
  `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy` using the shared Bob DyLean
  invariant (`HandoverXnKeyInv`) and origin lemmas (`HandoverXnAgreeOrigin`).
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXn
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnAgreeOrigin

open DY Tamarin
open Tamarin.Notation

namespace «5G_xn_handover»

open KeyInv

theorem injectiveagreement_ue_tran_k_gnb_proof : injectiveagreement_ue_tran_k_gnb := by
  rintro tr h hlin hrestr a b r i hi
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  have hi0 := hi
  rw [hes_eq, actionAt_build trace_disjoint] at hi0
  obtain ⟨ri, hri, hmem⟩ := hi0
  obtain ⟨u0, u2, guti, K0, K, Kamf, Kg, NH, ncc, SRAN, CN, Cn, ncc_in,
    hlin0, hu0, hu2, hHT, hHSRAN, hHS, -, hmode⟩ := ue_commit_origin hes hri hmem
  rw [← hes_eq] at hHT hHSRAN hHS
  obtain ⟨q, rq, σq, hsq, hstq, hrq, hKfr, rfl, rfl, rfl, rfl, hu0_eq⟩ := st1ue_origin hes hu0
  have hst0 : (trP.erase.at? u0 : Option (StE Fact)) =
      some ⟨LFact.user (Fact.St_1_UE a guti K0 K (KDF K a) (KDF (KDF K a) MAX) (KDF (KDF K a) MAX)
        (pub "0") SRAN)⟩ := by
    rw [hes_eq, at?_build_st trace_disjoint, hu0]; rfl
  have hinv0 := stored_inv hinv hst0
  have hsP : supiOk a trP := supiOk_later (Trace.prefix_le trP u0) hinv0.1.1
  have hkP : seafOk a K trP := seafOk_later (Trace.prefix_le trP u0) hinv0.1.2.1
  -- Analyze the received `senc(<"ho_init", b, ncc_in, Cn>, Kg)`
  have hu2' : es[u2]? = some (.st (.In (node "senc" [⟪pub "ho_init", b, ncc_in, Cn⟫, KDF (KDF K a) MAX]))) := by
    rw [← esenc]; exact hu2
  obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu2'
  have hK : ActionAt trP.erase p0.length
      (LAction.K (node "senc" [⟪pub "ho_init", b, ncc_in, Cn⟫, KDF (KDF K a) MAX]) : LAction Action) := by
    rw [hes_eq, actionAt_build trace_disjoint]
    refine ⟨isendInst (node "senc" [⟪pub "ho_init", b, ncc_in, Cn⟫, KDF (KDF K a) MAX]), ?_,
      by simp [isendInst]⟩
    rw [getElem?_of_prefix hp0 (by simp)]
    simp
  obtain ⟨rk, hrk, hmk⟩ := hK
  have hkp : (node "senc" [⟪pub "ho_init", b, ncc_in, Cn⟫, KDF (KDF K a) MAX]).Publishable
      (trP.prefix p0.length) := Trace.eventInv_of_eventLoggedAt rk _ trP hinv hrk _ hmk
  rcases (senc_inv hkp).2 with ⟨-, hpk⟩ | ⟨-, hkgp⟩
  · -- Honest `ho_init` sent by S-RAN from `St_3_SRAN`
    have hsent := sranSentHoInit_later (Trace.erase.mono _ _ (Trace.prefix_le trP p0.length))
      (hpk.1 b ncc_in Cn rfl)
    rw [hes_eq] at hsent
    obtain ⟨i3, S_ran, Ks_sran, cid_sran, hi3⟩ := hsent
    obtain ⟨u_s2, u_ack, Co, hu_s2, hu_ack⟩ := st3sran_origin hes (es_of_at hi3)
    obtain ⟨ps, rps, σps, hsps, u_s1, NH_s, ncc0_s, pdu_s, hstps, hcid_fr, hu_s1, hsnd_ps, hmode_s⟩ :=
      st2sran_origin hes hu_s2
    obtain ⟨q', rq', σq', hsq', K', S', CN', guti', K0', hstq', hrq', hK'fr, hKg', rfl, -, hpdu_q', hue_q'⟩ :=
      st1sran_origin hes hu_s1
    -- Align `q'` with `q` via `K = K'`
    have hKK : K = K' := (kdf_inj (kdf_inj hKg').1).1
    have hkn : 0 < rq.nFresh := by rcases hrq with rfl | rfl <;> decide
    have hkn' : 0 < rq'.nFresh := by rcases hrq' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    obtain ⟨hql, rfl, -⟩ := hstq.fresh_unique rule_names_nodup hstq' hkn hkn' (hKfr.symm.trans (hKK.trans hK'fr))
    have hue_same : es[q.length + rq.nFresh + 1 + 6]? =
        some (.st (.user (Fact.St_1_UE S' guti' K0' K' (KDF K' S') (KDF (KDF K a) MAX)
          (KDF (KDF K a) MAX) (pub "0") S_ran))) := by
      rw [hql]; exact hue_q'
    rw [← hu0_eq, hu0] at hue_same
    simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.St_1_UE.injEq] at hue_same
    obtain ⟨hSa, -, -, -, -, -, -, -, hSranEq⟩ := hue_same
    subst hSa hSranEq
    -- Align HKD vs VKD so `Ks_sran = r`
    have hKs_eq : Ks_sran = r := by
      rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hmode_s with ⟨-, rfl, -⟩ | ⟨-, -, hncc, -⟩
        · rfl
        · exact (union_pub_ne_pub hncc.symm).elim
      · rcases hmode_s with ⟨-, -, hncc⟩ | ⟨-, rfl, -, hineq⟩
        · exact (union_pub_ne_pub hncc).elim
        · rcases hrq' with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · rw [← hes_eq] at hineq
            exact absurd rfl (hrestr.1 (pub "0") (pub "0") _ hineq)
          · rw [← hKK]
    -- Trace `RcvS ho_req_ack` back to `tran_rcv_ho_req_snd_ack`
    rcases rcvs_origin hes hu_ack with ⟨i_ack, hi_ack⟩ | ⟨⟨k0, hk0⟩, -⟩
    · obtain ⟨ev_run, u_pdu_tr, u_rcv_ho, Ks_tr, pdu_tr, CN_tr, S_tr, hrun, hpdu_tr, hrcv_ho⟩ :=
        ho_req_ack_snd_origin hes hi_ack
      -- Trace `RcvS ho_req` back to `sran_snd_ho_req_*`
      rcases rcvs_origin hes hrcv_ho with ⟨i_ho, hi_ho⟩ | ⟨⟨k0, hk0⟩, -⟩
      · obtain ⟨ps', rps', σps', hsps', _, _, _, _, _, _, hstps', hcid_fr', _, hi_ho_eq, _, _, _, _, hmode_s'⟩ :=
          ho_req_snd_origin hes hi_ho
        have hpsn : 0 < rps.nFresh := by rcases hmode_s with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        have hpsn' : 0 < rps'.nFresh := by rcases hmode_s' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        obtain ⟨hpsl, rfl, -⟩ := hstps.fresh_unique rule_names_nodup hstps' hpsn hpsn'
          (hcid_fr.symm.trans hcid_fr')
        rw [hpsl, ← hi_ho_eq, hi_ho] at hsnd_ps
        simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.SndS.injEq] at hsnd_ps
        have hinj := tuple_inj sig_known rfl (by simp) hsnd_ps.2.2.2
        simp only [List.cons.injEq, and_true] at hinj
        obtain ⟨-, -, hKs_tr, -, -, hpdu_eq⟩ := hinj
        subst hpdu_eq
        obtain ⟨-, hS_eq, -⟩ := pdu_args_eq hes hpdu_tr hpdu_q'
        rw [hS_eq, hKs_tr, hKs_eq, ← hes_eq] at hrun
        refine .inl ⟨ev_run, hrun, ?_⟩
        -- Injectivity: any UE commit with the same `r` consumes the same `St_1_UE` handle `u0`
        rintro ⟨a2, b2, i2, hi2, hne⟩
        rw [hes_eq, actionAt_build trace_disjoint] at hi2
        obtain ⟨ri2, hri2, hmem2⟩ := hi2
        obtain ⟨u0', _, _, _, K2, _, _, _, _, _, _, _, _, hlin0', hu0', _, _, _, _, _, hmode2⟩ :=
          ue_commit_origin hes hri2 hmem2
        obtain ⟨q2, rq2, σq2, hsq2, hstq2, hrq2, hK2fr, rfl, rfl, rfl, rfl, hu0'_eq⟩ :=
          st1ue_origin hes hu0'
        have hK12 : K = K2 := by
          rcases hmode with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hmode2 with ⟨-, he⟩ | ⟨-, he⟩
          · exact (kdf_inj (kdf_inj (kdf_inj he).1).1).1
          · exact (kdf_ne_pub (kdf_inj (kdf_inj he).1).2.symm).elim
          · exact (kdf_ne_pub (kdf_inj (kdf_inj he).1).2).elim
          · exact (kdf_inj (kdf_inj (kdf_inj he).1).1).1
        have hkn2 : 0 < rq2.nFresh := by rcases hrq2 with rfl | rfl <;> decide
        obtain ⟨hql2, rfl, -⟩ := hstq.fresh_unique rule_names_nodup hstq2 hkn hkn2
          (hKfr.symm.trans (hK12.trans hK2fr))
        have huu : u0 = u0' := by rw [hu0_eq, hu0'_eq, hql2]
        subst huu
        obtain ⟨h12, -⟩ := hl _ _ 0 0 _ _ _ hri hri2 hlin0 hlin0'
        exact hne h12.symm
      · rw [← hes_eq] at hk0
        exact .inr ⟨SRAN, _, k0, hk0, hHSRAN⟩
    · rw [← hes_eq] at hk0
      exact .inr ⟨b, _, k0, hk0, hHT⟩
  · -- Compromised `K_gNB`
    have hkgp' := lpub (Trace.prefix_le trP p0.length) hkgp
    have hcor : ((KDF (KDF K a) MAX).label trP).IsCorrupt trP.erase :=
      hkgp'.2 trP.erase (Trace.le_refl _) trivial
    rcases k_gnb_corrupt hinv hsP hkP hcor with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨⟨k, hk⟩, -⟩
    · exact .inr ⟨a, _, k, hk, hHS⟩
    · exact .inr ⟨a, _, k, hk, hHS⟩
    · exact .inr ⟨a, _, k, hk, hHS⟩

end «5G_xn_handover»

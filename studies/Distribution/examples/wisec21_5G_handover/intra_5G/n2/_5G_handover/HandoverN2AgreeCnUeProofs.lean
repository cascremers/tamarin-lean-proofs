/-
  Proof of `injectiveagreement_cn_ue_k_amf` for
  `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy` using the shared Bob DyLean
  invariant (`HandoverN2KeyInv`) and origin lemmas (`HandoverN2AgreeOrigin`).
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2AgreeOrigin

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

open KeyInv

theorem injectiveagreement_cn_ue_k_amf_proof : injectiveagreement_cn_ue_k_amf := by
  rintro tr h hlin - a b q i hi
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_n2_inv tr h
  have hi0 := hi
  rw [hes_eq, actionAt_build trace_disjoint] at hi0
  obtain ⟨ri, hri, hmem⟩ := hi0
  obtain ⟨u0, u2, u3, K, Ks, guti, SRAN, TRAN, pduS, pduT, NH, ncc, HN,
      hlin0, hu0, hu2, hu3, -, -, hHS, -⟩ := cn_commit_ue_origin hes hri hmem
  rw [← hes_eq] at hHS
  obtain ⟨u2_cn, NASC, hch, hu2_cn⟩ := st7cn_chain27 hes hu0
  obtain ⟨pf, rf, σf, hsf, u1_cn, -, ri_f, Kamf0, NH0, ncc0, -, -, hu2_cn_eq, hev_f, hlin_f,
      hu1_cn, -, -, -, hmode_f⟩ := st2cn_origin hes hu2_cn
  obtain ⟨p, rp, σp, hsp, S_init, guti_init, K0_init, hstp, hsrcp, hKfr, rfl, -, -, hu1_eq,
      hpdu_p, hue_p⟩ := st1cn_origin hes hu1_cn
  obtain ⟨-, hSb, -⟩ := pdu_args_eq hes hu2 hpdu_p
  subst hSb
  have hst_ue : (trP.erase.at? (p.length + rp.nFresh + 1 + 6) : Option (StE Fact)) =
      some ⟨LFact.user (Fact.St_1_UE b guti_init K0_init K (KDF K b) (KDF (KDF K b) MAX)
        (KDF (KDF K b) MAX) (pub "0") SRAN a HN)⟩ := by
    rw [hes_eq, at?_build_st trace_disjoint, hue_p]; rfl
  have hinv_ue := stored_inv hinv hst_ue
  have hsP : supiOk b trP := supiOk_later (Trace.prefix_le trP _) hinv_ue.1
  have hkP : seafOk b K trP := seafOk_later (Trace.prefix_le trP _) hinv_ue.2.1
  have hq_form : q = KDF K b ∨ q = KDF (KDF K b) K01 := by
    rcases hmode_f with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
    · exact .inl rfl
    · exact .inr rfl
  by_cases hrev : ∃ X data k, ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
      ActionAt trP.erase i (LAction.user (Action.Honest X))
  · exact .inr hrev
  have hu3' : es[u3]? = some (.st (.In (node "senc" [pub "registration_complete", q]))) := by
    rw [← esenc]; exact hu3
  obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu3'
  have hK : ActionAt trP.erase p0.length
      (LAction.K (node "senc" [pub "registration_complete", q]) : LAction Action) := by
    rw [hes_eq, actionAt_build trace_disjoint]
    refine ⟨isendInst (node "senc" [pub "registration_complete", q]), ?_, by simp [isendInst]⟩
    rw [getElem?_of_prefix hp0 (by simp)]; simp
  obtain ⟨rk, hrk, hmk⟩ := hK
  have hkp : (node "senc" [pub "registration_complete", q]).Publishable (trP.prefix p0.length) :=
    Trace.eventInv_of_eventLoggedAt rk _ trP hinv hrk _ hmk
  rcases (senc_inv hkp).2 with ⟨-, hpk⟩ | ⟨-, hqp⟩
  · -- Honest `registration_complete` gives `Running(S', C', <"CN", "UE", <"K_AMF", q>>)`
    obtain ⟨S', C', j, hj⟩ := hpk.2.2.1 rfl
    have hj' := actionAt_later (Trace.erase.mono _ _ (Trace.prefix_le trP p0.length)) hj
    have hj_es := hj'
    rw [hes_eq] at hj_es
    obtain ⟨K', k_ue, P', hfK', hq', hk_ue⟩ := ue_running_cn_origin hes hj_es
    have hSb' : S' = b := by
      rcases hq_form with rfl | rfl <;> rcases hq' with h1 | h1
      · exact (kdf_inj h1).2.symm
      · exact absurd (kdf_inj h1).1 (fresh_ne_kdf hkP.1)
      · exact absurd (kdf_inj h1).1 (fresh_ne_kdf hfK' |>.symm)
      · exact (kdf_inj (kdf_inj h1).1).2.symm
    subst hSb'
    obtain ⟨k_ue2, P2, hk_ue2⟩ := ue_of_pdu hes u2 _ _ hu2
    have hCa : C' = a := ue_fact_cn_unique hes hk_ue hk_ue2
    subst hCa
    refine .inl ⟨j, hj', ?_⟩
    -- Injectivity: `q` determines `K` → same `init_UE`/`init_next_handover` step → same `St_1_CN`
    -- → same `St_2_CN` → same `St_7_CN` (`chain27_det`) → same commit step
    rintro ⟨a2, b2, i2, hi2, hne⟩
    rw [hes_eq, actionAt_build trace_disjoint] at hi2
    obtain ⟨ri2, hri2, hmem2⟩ := hi2
    obtain ⟨u0', _, _, K2, _, _, SRAN2, _, _, _, _, _, HN2, hlin0', hu0', -, -, -, -, -, -⟩ :=
      cn_commit_ue_origin hes hri2 hmem2
    obtain ⟨u2_cn', _, hch', hu2_cn'⟩ := st7cn_chain27 hes hu0'
    obtain ⟨pf', rf', σf', hsf', u1_cn', -, ri_f', Kamf0', _, _, _, -, hu2_cn'_eq, hev_f', hlin_f',
        hu1_cn', -, -, -, hmode_f'⟩ := st2cn_origin hes hu2_cn'
    obtain ⟨p', rp', σp', hsp', S2, guti2, K02, hstp', hsrcp', hK2fr, rfl, -, -, hu1'_eq,
        -, hue_p'⟩ := st1cn_origin hes hu1_cn'
    have hst_ue2 : (trP.erase.at? (p'.length + rp'.nFresh + 1 + 6) : Option (StE Fact)) =
        some ⟨LFact.user (Fact.St_1_UE S2 guti2 K02 K2 (KDF K2 S2) (KDF (KDF K2 S2) MAX)
          (KDF (KDF K2 S2) MAX) (pub "0") SRAN2 a2 HN2)⟩ := by
      rw [hes_eq, at?_build_st trace_disjoint, hue_p']; rfl
    have hfK2 : isFresh K2 = true := (stored_inv hinv hst_ue2).2.1.1
    have hq2_form : q = KDF K2 S2 ∨ q = KDF (KDF K2 S2) K01 := by
      rcases hmode_f' with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
      · exact .inl rfl
      · exact .inr rfl
    have hKK2 : K = K2 := by
      rcases hq_form with rfl | rfl <;> rcases hq2_form with h1 | h1
      · exact (kdf_inj h1).1
      · exact absurd (kdf_inj h1).1 (fresh_ne_kdf hkP.1)
      · exact absurd (kdf_inj h1).1 (fresh_ne_kdf hfK2 |>.symm)
      · exact (kdf_inj (kdf_inj h1).1).1
    have hn1 : 0 < rp.nFresh := by rcases hsrcp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    have hn2 : 0 < rp'.nFresh := by rcases hsrcp' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    obtain ⟨hpl, rfl, -⟩ := hstp.fresh_unique rule_names_nodup hstp' hn1 hn2
      (hKfr.symm.trans (hKK2.trans hK2fr))
    have hu1_same : u1_cn = u1_cn' := by rw [hu1_eq, hu1'_eq, hpl]
    subst hu1_same
    obtain ⟨hef_eq, -⟩ := hl _ _ 0 0 u1_cn _ _ hev_f hev_f' hlin_f hlin_f'
    have hu2_same : u2_cn = u2_cn' := by rw [hu2_cn_eq, hu2_cn'_eq, hef_eq]
    subst hu2_same
    have hu0_same := chain27_det hl hu0 hu0' hch hch'
    subst hu0_same
    obtain ⟨h12, -⟩ := hl _ _ 0 0 u0 _ _ hri hri2 hlin0 hlin0'
    exact hne h12.symm
  · have hqp' := lpub (Trace.prefix_le trP p0.length) hqp
    have hcor : (q.label trP).IsCorrupt trP.erase :=
      hqp'.2 trP.erase (Trace.le_refl _) trivial
    rcases hq_form with rfl | rfl
    · rcases k_amf0_corrupt hinv hsP hkP hcor with ⟨k', hk'⟩ | ⟨⟨k', hk'⟩, -⟩
      · exact (hrev ⟨b, _, k', hk', hHS⟩).elim
      · exact (hrev ⟨b, _, k', hk', hHS⟩).elim
    · rcases k_amf1_corrupt hinv hsP hkP hcor with ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨⟨k', hk'⟩, -⟩
      · exact (hrev ⟨b, _, k', hk', hHS⟩).elim
      · exact (hrev ⟨b, _, k', hk', hHS⟩).elim
      · exact (hrev ⟨b, _, k', hk', hHS⟩).elim

end «5G_n2_handover»

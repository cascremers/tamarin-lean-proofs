import Generated.Correspondence.Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs.Shared.BC_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs.Shared.AkaBindingExport

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

namespace BB

/-- **`injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev`**: the SEAF's `K_seaf` is an HSS session's, whose
    `RES_star` the SEAF received, so a UE of the session's key ran on the `K_seaf` of the counter of the MAC it
    checked (`commitOk`), which is the session's (one `Src` per `RAND`); the SUPI that the SEAF commits to is
    the session's (the binding channel, `Orig.aca_bind`), so that UE's; one SEAF commit per `K_seaf`
    (`Orig.seaf_kseaf_unique`; an injected `aia` makes `K_seaf` known: `kseaf_known`). -/
private theorem L1_core : injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev := by
  intro tr h hlin _ a b t i hi
  have hd : TraceDisjoint Fact Action := trace_disjoint
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable hd h
  have hl : LinearE es := (linear_build hd es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  have toB : ∀ {q : Nat} {x : LAction Action}, ActionAt trP.erase q x → ActionAt (build es) q x := by
    intro q x hx; rw [← hes_eq]; exact hx
  have ofE : ∀ {q : Nat} {ri : RuleInstance Action} {x : LAction Action}, es[q]? = some (.ev ri) →
      x ∈ ri.actions → ActionAt trP.erase q x := by
    intro q ri x hq hm; rw [hes_eq]; exact (actionAt_build hd es q _).2 ⟨ri, hq, hm⟩
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  -- the commit's step
  obtain ⟨ri0, hri0, hmem0⟩ := (actionAt_build hd es i _).1 (toB hi)
  obtain ⟨pre0, r0, σ0, hs0, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri0 hmem0
  bb_act_origin hact <;> bb_tag_simp hact
  obtain ⟨rfl, rfl, rfl⟩ := hact
  have hHN := ofE (x := LAction.user (Action.Honest σ0.idHN)) hri0 (by simp [Rule.instAt, mkInstance, seaf_receive_aca])
  have hSN := ofE (x := LAction.user (Action.Honest σ0.idSN)) hri0 (by simp [Rule.instAt, mkInstance, seaf_receive_aca])
  have hSU := ofE (x := LAction.user (Action.Honest σ0.supi)) hri0 (by simp [Rule.instAt, mkInstance, seaf_receive_aca])
  rcases hok σ0.K_seaf rfl with ⟨X, ⟨r, hr⟩, hX⟩ | ⟨X, key, r, hr, hX⟩ |
      ⟨k, R, Sq, S, supiU, idHNU, sqnU, j, eK, hsrcq, hsubU, hj, hsrcS⟩
  · exact .inr ⟨X, r, act_full hr, ri, hri, hX⟩
  · exact .inl (.inr ⟨X, key, r, act_full hr, ri, hri, hX⟩)
  rcases Orig.aca_bind hes hl hstep with ⟨q, rq, R', HX', AU', hq, hm, -⟩ |
      ⟨p6, σ6, hs6, s6, eK6, hn6, sn6, ⟨u, hu⟩, hcase⟩
  · exact .inr ⟨σ0.idHN, q, ofE hq hm, hHN⟩
  -- the HSS session: its key is the commit clause's, its SUPI the UE's
  have hltk : ltkOk σ6.supi σ6.idHN σ6.k σ6.sqn_root trP := stored_es hinv hes_eq hu
  have e6 : kseafF σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
      σ6.idSN (union(pub "1", σ6.SqnHSS)) = kseafF k R σ0.idSN Sq := eK6.symm.trans eK
  obtain ⟨rfl, -, -, -⟩ := kseafF_inj e6
  obtain ⟨esu, -⟩ := subRel_unique hinv hltk.1 (subRel_prefix hsubU)
  have hnS6 : IsNormal sig σ6.SqnHSS := by
    have hw := s6.wf
    simp only [hss_receive_air_send_aia] at hw
    exact hw.2.2.2.2.2.2.2.2.1
  have huN6 : uN (union(pub "1", σ6.SqnHSS)) := union_node (.pub _ (isPub_pub _)) hnS6
  -- a known `K_seaf`: a channel compromise of the serving network, or a key reveal by the home network
  have secret : (σ0.K_seaf.label trP).IsCorrupt trP.erase →
      (∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
        ActionAt trP.erase (pre0.length + seaf_receive_aca.nFresh) (LAction.user (Action.Honest X))) ∨
      ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
        ActionAt trP.erase (pre0.length + seaf_receive_aca.nFresh) (LAction.user (Action.Honest X)) := by
    intro hc
    rw [eK6] at hc
    rcases kseaf_known hinv hltk.1 hltk.2.1 huN6 hc with ⟨r, hr⟩ | ⟨r, -, hr⟩
    · exact .inr ⟨σ0.idSN, r, by rw [← sn6]; exact hr, hSN⟩
    · exact .inl ⟨σ0.idHN, _, r, by rw [← hn6]; exact hr, hHN⟩
  rcases hcase with ⟨q, rq, hq, hm⟩ | ⟨q, rq, hq, hm⟩ | hsupi
  · exact .inr ⟨σ0.idHN, q, ofE hq hm, hHN⟩
  · exact .inr ⟨σ0.idSN, q, ofE hq hm, hSN⟩
  have esU : supiU = σ0.supi := esu.symm.trans hsupi
  subst esU
  rcases hsrcS with ⟨j1, hj1⟩ | ⟨j', hj'⟩
  · obtain ⟨j2, hj2⟩ := hsrcq
    have hAU := Orig.src_unique hd hes hl (toB (act_full hj1)) (toB (act_full hj2))
    obtain rfl : S = Sq := autn_inj hAU
    have hrun : ActionAt trP.erase j (LAction.user (Action.Running σ0.supi σ0.idSN
        ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", σ0.K_seaf⟫⟫)) := by
      rw [eK]; exact act_full hj
    by_cases hu1 : ∃ a2 b2 i2, ActionAt trP.erase i2
        (LAction.user (Action.Commit a2 b2 ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", σ0.K_seaf⟫⟫)) ∧
        ¬i2 = pre0.length + seaf_receive_aca.nFresh
    · obtain ⟨a2, b2, i2, hi2, hne⟩ := hu1
      rcases Orig.seaf_kseaf_unique hd hes hl (toB hi) (toB hi2) with e | ⟨q, rq, A, R2, HX2, AU2, hq, -, hm⟩
      · exact absurd e.symm hne
      · exact (secret (injected_key hinv (ofE hq hm))).elim (fun h => .inl (.inr h)) Or.inr
    · exact .inl (.inl ⟨j, ⟨hrun, act_lt hj⟩, hu1⟩)
  · exact .inl (.inr ⟨σ0.supi, _, j', act_full hj', hSU⟩)

end BB

theorem injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev.deep := by
  apply injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev.semantics_iff.2
  exact BB.L1_core

-- The corpus audit also checks the original named proposition.
theorem injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev_proof : injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev :=
  injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev.semantics_iff.1 injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev_semantics

end «5G_aka»

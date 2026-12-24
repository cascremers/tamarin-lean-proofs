/-
  Design document §16: the rule obligations of the authentication steps of
  `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA.spthy`, for the invariant of `AKABindInvSetup.lean`: the
  HSS sends `aia` (`hss_receive_air_send_aia`), the SEAF receives it (`seaf_receive_aia_send_authReq`),
  the UE checks the MAC and publishes `RES_star` (`ue_receive_authReq_freshness_success_send_authResp`), the
  SEAF checks `RES_star` (`seaf_receive_authResp_send_ac`) and commits (`seaf_receive_aca`), and the UE
  confirms the key (`ue_key_confirmation`).
-/
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.AKABindRulesG1

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».BB

/-! ## Subscriptions and published `RES_star` -/

/-- Two subscriptions with the same key are one: the same SUPI (positions) and home network (the event
    at `p + 3` logs one `Subscribe`). -/
theorem subRel_unique {tr : ProofTrace} (htr : tr.Invariant) {s h k q s' h' q' : Bytes}
    (h1 : subRel s h k q tr.erase) (h2 : subRel s' h' k q' tr.erase) : s = s' ∧ h = h' := by
  obtain ⟨p, rfl, ek, -, hs⟩ := h1
  obtain ⟨p', rfl, ek', -, hs'⟩ := h2
  obtain rfl : p = p' := by have := freshAt_inj (ek.symm.trans ek'); omega
  refine ⟨rfl, ?_⟩
  obtain ⟨ri, hri, -, ⟨-, sqn, k0, hacts⟩⟩ := act_inv htr hs
  obtain ⟨ri', hri', hm'⟩ := hs'
  obtain rfl := eventLoggedAt_unique hri hri'
  rw [hacts] at hm'
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, List.not_mem_nil, or_false,
    reduceCtorEq] at hm'
  exact hm'.2.symm

theorem subRel_prefix {tr : ProofTrace} {j : Nat} {s h k q : Bytes} (h1 : subRel s h k q (tr.prefix j).erase) :
    subRel s h k q tr.erase :=
  subRel_later (prefix_erase_le tr j) h1

/-- **A revealed subscriber key was revealed by its SUPI and its home network.** -/
theorem krev {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hc : revOf tr.erase ⟪pub "k", k⟫) :
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) ∧
      ActionAt tr.erase j (LAction.user (Action.Rev idHN ⟪pub "k", k⟫)) := by
  obtain ⟨j, X, hj⟩ := hc
  obtain ⟨ri, hri, -, hrev⟩ := act_inv htr hj
  obtain ⟨supi', idHN', sqn', hsub', hm1, hm2⟩ := hrev k rfl
  obtain ⟨rfl, rfl⟩ := subRel_unique htr hsub (subRel_prefix hsub')
  exact ⟨j, ⟨ri, hri, hm1⟩, ⟨ri, hri, hm2⟩⟩

/-- A published `RES_star` is a `RES_star`. -/
theorem resPub_shape {tr : ProofTrace} (htr : tr.Invariant) {r : Bytes} (h : resPub tr.erase r) :
    ∃ k R sn, r = resStar k R sn := by
  obtain ⟨j, a, b, hj⟩ := h
  obtain ⟨ri, hri, -, hrun⟩ := act_inv htr hj
  obtain ⟨k, R, sn, -, -, -, -, e, -⟩ := hrun r rfl
  exact ⟨k, R, sn, e⟩

/-- **A corrupt `K_seaf`** (union node `SQN`, key of the subscription of `supi` to `idHN`): `sn`'s channels
    are compromised, or the key was revealed by `supi` and `idHN`. -/
theorem kseaf_known {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn R sn S : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hk : kOk k tr) (hS : uN S)
    (hc : ((kseafF k R sn S).label tr).IsCorrupt tr.erase) :
    scRev tr.erase sn ∨ ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) ∧
      ActionAt tr.erase j (LAction.user (Action.Rev idHN ⟪pub "k", k⟫)) := by
  rcases kseafF_corrupt hc with h | h | h | h
  · exact .inl h
  · obtain ⟨k', R', sn', e⟩ := resPub_shape htr h
    exact absurd e.symm (resStar_ne_kseaf hS).1
  · obtain ⟨k', R', sn', e⟩ := resPub_shape htr h
    exact absurd e.symm (resStar_ne_kseaf hS).2
  · rw [hk.2.1] at h
    exact .inr (krev htr hsub h)

/-! ## The HSS sends `aia` -/

theorem hss_receive_air_send_aia_ok : RuleInvF hss_receive_air_send_aia pubL := ⟨by
  intro σ hs fr tr hwf _ hfr _ _ hprems
  have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid σ.idSN σ.idHN
    ⟪pub "air", hss_receive_air_send_aia.msgIn σ fr⟫))) (by simp [hss_receive_air_send_aia])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [hss_receive_air_send_aia])
  have h4 := hprems (Prem.linear (LFact.user (Fact.Sqn_HSS σ.supi σ.idHN σ.SqnHSS σ.sqn_root σ.count)))
    (by simp [hss_receive_air_send_aia])
  have h5 := hprems (Prem.linear (LFact.In σ.count)) (by simp [hss_receive_air_send_aia])
  simp only [Prem.fact, stateInv_user] at h2 h3 h4
  simp only [Prem.fact, stateInv_In] at h5
  have h2 : chanOk σ.cid σ.idSN σ.idHN ⟪pub "air", hss_receive_air_send_aia.msgIn σ fr⟫ tr := h2
  have h3 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h3
  have h4 : σ.SqnHSS.Publishable tr ∧ σ.count.Publishable tr := h4
  have hm : (⟪pub "air", hss_receive_air_send_aia.msgIn σ fr⟫ : Bytes).Publishable tr := by
    rcases h2.2.2.2 with ⟨hm, -⟩ | ⟨R, HX, K, AU, e, -⟩
    · exact hm
    · exact absurd e (pub_ne_tag (by decide) _ _)
  have hsn : σ.idSN.Publishable tr := by
    have hm2 : (⟪hss_receive_air_send_aia.suci σ fr, ⟪pub "5G", σ.idSN⟫⟫ : Bytes).Publishable tr :=
      (pair_args_pub hm).2
    exact (pair_args_pub (pair_args_pub hm2).2).2
  obtain ⟨-, -, -, -, -, -, -, -, hnS, -⟩ := hwf
  have huN : uN (union(σ.SqnHSS, pub "1")) := union_node hnS (.pub _ (isPub_pub _))
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [hss_receive_air_send_aia]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [hss_receive_air_send_aia, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact runOk_ne1 (by decide) | exact runOk_ne2 (by decide)
  have h0 := lift3 hle (hfr 0 (by decide))
  have hR : (hss_receive_air_send_aia.RAND fr).Publishable tr' := pub_label h0.1 h0.2.1
  have hk := inv_later' hle h3.2.1.1
  have hsn' := pub_later hle hsn
  have hS : (union(σ.SqnHSS, pub "1")).Publishable tr' := app2_pub (pub_later hle h4.1) (pub_publishable _ _)
  have hK : (kseafF σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN (union(σ.SqnHSS, pub "1"))).Invariant tr' :=
    kseafF_inv hk hR.1 hsn'.1 hS
  have hHX : (SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr)).Publishable
      tr' := hx_pub hk hR.1 hsn'.1
  have hsrc : srcAt tr'.erase (hss_receive_air_send_aia.RAND fr)
      (autn σ.k (hss_receive_air_send_aia.RAND fr) (union(σ.SqnHSS, pub "1"))) :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia])⟩
  have hAU : (autn σ.k (hss_receive_air_send_aia.RAND fr) (union(σ.SqnHSS, pub "1"))).Publishable tr' := by
    refine pair_pub (app2_pub hS (f5_pub hk hR.1)) ?_
    rw [hf1]
    refine kdf_pub (by simp [isKdf]) (inv2 hk (pair_inv hS.1 hR.1)) ?_
    rw [kdfLab_f1]
    exact .inl ⟨_, _, _, rfl, hsrc⟩
  intro c hc
  simp only [hss_receive_air_send_aia, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨pub_later hle h3.2.2.1, pub_later hle h2.1⟩
  · exact ⟨hS, app2_pub (pub_later hle h4.2) (pub_publishable _ _)⟩
  · refine ⟨pub_later hle h2.1, pair_inv (pub_publishable _ _).1 (quad_inv hR.1 hHX.1 hK hAU.1), ?_, .inr ?_⟩
    · intro tr'' hle2 hsc
      have hK2 : (kseafF σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN (union(σ.SqnHSS, pub "1"))).Publishable
          tr'' := by
        show (KDF(KDF(⟪f3(σ.k, hss_receive_air_send_aia.RAND fr), f4(σ.k, hss_receive_air_send_aia.RAND fr)⟫,
          ⟪snid σ.idSN, xor(union(σ.SqnHSS, pub "1"), f5(σ.k, hss_receive_air_send_aia.RAND fr))⟫),
          snid σ.idSN)).Publishable tr''
        rw [hKDF (KDF(_, _))]
        refine kdf_pub (by simp [isKdf]) ?_ ?_
        · have := inv_later' hle2 hK
          rw [show kseafF σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN (union(σ.SqnHSS, pub "1")) =
            node "KDF" _ from hKDF _ _] at this
          exact (node_Invariant_kdf role_KDF (by decide) _ _).1 this
        · rw [kdfLab_KDF]
          exact .inr ⟨_, _, rfl, hsc⟩
      exact pair_pub (pub_publishable _ _) (quad_pub (pub_later hle2 hR) (pub_later hle2 hHX) hK2
        (pub_later hle2 hAU))
    · exact ⟨_, _, _, _, rfl, hR, hHX, hAU, hK, σ.k, union(σ.SqnHSS, pub "1"), σ.supi, σ.sqn_root, rfl, rfl,
        hsrc, (ltkOk_later hle h3).1, kOk_later hle h3.2.1, hS, huN⟩⟩

/-! ## The SEAF receives `aia` -/

theorem seaf_receive_aia_send_authReq_ok : RuleInvF seaf_receive_aia_send_authReq pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.cid)))
      (by simp [seaf_receive_aia_send_authReq])
    have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid σ.idHN σ.idSN
      ⟪pub "aia", seaf_receive_aia_send_authReq.msgIn σ fr⟫))) (by simp [seaf_receive_aia_send_authReq])
    simp only [Prem.fact, stateInv_user] at h1 h2
    obtain ⟨hsn, hcs, hid, hcid⟩ : σ.SNID.Publishable tr ∧ σ.conc_supi.Publishable tr ∧ σ.idHN.Publishable tr ∧
        σ.cid.Publishable tr := h1
    have h2 : chanOk σ.cid σ.idHN σ.idSN ⟪pub "aia", ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫⟫ tr := h2
    have key : σ.RAND.Publishable tr ∧ σ.AUTN.Publishable tr ∧ σ.K_seaf.Invariant tr ∧
        seafAia σ.idSN σ.idHN σ.RAND σ.HXRES_star σ.K_seaf tr := by
      rcases h2.2.2.2 with ⟨hm, hsc⟩ | ⟨R, HX, K, AU, e, hR, -, hA, hK, hv⟩
      · obtain ⟨hR, -, hK, hA⟩ := quad_args_pub (pair_args_pub hm).2
        exact ⟨hR, hA, hK.1, .inl ⟨hsc _ rfl, hK⟩⟩
      · obtain ⟨e1, e2, e3, e4⟩ := tuple4_inj (pair_inj e).2
        subst e1 e2 e3 e4
        exact ⟨hR, hA, hK, .inr hv⟩
    obtain ⟨hR, hA, hK, hv⟩ := key
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_aia_send_authReq, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · trivial
      · exact runOk_ne1 (by decide)
    · intro c hc
      simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at hc
      subst hc
      exact ⟨pub_later hle hsn, pub_later hle hcs, pub_later hle hid, pub_later hle hR, pub_later hle hcid,
        inv_later' hle hK, seafAia_later hle hv⟩
    · intro o ho
      simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at ho
      subst ho
      exact triple_pub (pub_later hle hR) (pub_later hle hA) (pub_later hle hsn)⟩

/-! ## The UE checks the MAC and publishes `RES_star` -/

theorem ue_receive_authReq_freshness_success_send_authResp_ok :
    RuleInvF ue_receive_authReq_freshness_success_send_authResp pubL := ⟨by
  intro σ hs fr tr hwf htr _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.SqnUE σ.sqn_root σ.count)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have h3 := hprems (Prem.linear (LFact.In (ue_receive_authReq_freshness_success_send_authResp.msgIn σ fr)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  have h3 : (⟪σ.RAND, ⟪xor(union(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)),
    f1(σ.k, ⟪union(σ.SqnUE, σ.dif), σ.RAND⟫)⟫, snid σ.idSN⟫ : Bytes).Publishable tr := h3
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.SqnUE.Publishable tr ∧ σ.count.Publishable tr := h2
  obtain ⟨-, -, -, -, -, hnSqn, -, -, hndif, -⟩ := hwf
  obtain ⟨hRAND, hAM, hsnid⟩ := triple_args_pub h3
  obtain ⟨hX, hM⟩ := pair_args_pub hAM
  have hidSN := (pair_args_pub hsnid).2
  obtain ⟨hL, hU⟩ := xor_union (k := σ.k) (R := σ.RAND) hnSqn hndif
  have hUp := xorArgs_publishable hX _ hU
  have hdif : σ.dif.Publishable tr := (union_args_pub hUp).2
  -- the MAC: an HSS logged its `Src`, or `k` was revealed
  have hcase : srcAt tr.erase σ.RAND (autn σ.k σ.RAND (union(σ.SqnUE, σ.dif))) ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev σ.supi ⟪pub "k", σ.k⟫)) := by
    rcases macAutn_corrupt (corrupt_of_canFlow hM.2) with h | h
    · exact .inl h
    · rw [h1.2.1.2.1] at h
      obtain ⟨j, hj, -⟩ := krev htr h1.1 h
      exact .inr ⟨j, hj⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · -- `Running(supi, idSN, <'SEAF','UE',<'RES_star', RES_star>>)`
      intro r hr
      obtain rfl := (pair_inj (triple_inj hr).2.2).2
      exact ⟨σ.k, σ.RAND, σ.idSN, σ.supi, σ.idHN, σ.sqn_root, union(σ.SqnUE, σ.dif), rfl, h1.1,
        by simp [ue_receive_authReq_freshness_success_send_authResp], hcase⟩
    · exact runOk_ne3 (by decide)
    · exact runOk_ne3 (by decide)
    · exact runOk_ne1 (by decide)
    · exact runOk_ne1 (by decide)
    · exact True.intro
    · exact True.intro
    · exact commitOk_ne1 (by decide)
    · exact commitOk_ne1 (by decide)
    · exact commitOk_ne1 (by decide)
    · exact commitOk_ne1 (by decide)
    · exact commitOk_ne1 (by decide)
    · exact True.intro
    · exact True.intro
    · exact True.intro
  · have hk := inv_later' hle h1.2.1.1
    have hR := pub_later hle hRAND
    intro c hc
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨ltkOk_later hle h1, kseafF_inv hk hR.1 (pub_later hle hidSN).1 (pub_later hle hUp),
        σ.RAND, union(σ.SqnUE, σ.dif), rfl, hL⟩
    · exact ⟨pub_later hle hUp, app2_pub (pub_later hle h2.2) (pub_later hle hdif)⟩
  · intro o ho
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_singleton] at ho
    subst ho
    have hk := inv_later' hle h1.2.1.1
    have hR := pub_later hle hRAND
    show (resStar σ.k σ.RAND σ.idSN).Publishable tr'
    have hinv := resStar_inv hk hR.1 (pub_later hle hidSN).1
    rw [show resStar σ.k σ.RAND σ.idSN = node "KDF" _ from hKDF _ _] at hinv ⊢
    refine kdf_pub (by simp [isKdf]) ((node_Invariant_kdf role_KDF (by decide) _ _).1 hinv) ?_
    rw [kdfLab_KDF]
    refine .inl ⟨tr.length, σ.supi, σ.idSN, ?_⟩
    rw [← hKDF]
    exact actionAt_of_loggedAt hlog (by simp [ue_receive_authReq_freshness_success_send_authResp])⟩

/-! ## The SEAF checks `RES_star` -/

theorem seaf_receive_authResp_send_ac_ok : RuleInvF seaf_receive_authResp_send_ac pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      (seaf_receive_authResp_send_ac.HXRES_star σ fr) σ.K_seaf σ.cid))) (by simp [seaf_receive_authResp_send_ac])
    have h2 := hprems (Prem.linear (LFact.In σ.RES_star)) (by simp [seaf_receive_authResp_send_ac])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    obtain ⟨hsn, hcs, hid, -, hcid, hK, hv⟩ : σ.SNID.Publishable tr ∧ σ.conc_supi.Publishable tr ∧
        σ.idHN.Publishable tr ∧ σ.RAND.Publishable tr ∧ σ.cid.Publishable tr ∧ σ.K_seaf.Invariant tr ∧
        seafAia σ.idSN σ.idHN σ.RAND (SHA256(σ.RES_star, σ.RAND)) σ.K_seaf tr := h1
    have hres : seafRes σ.idSN σ.idHN σ.RAND σ.RES_star σ.K_seaf tr := by
      rcases hv with h | ⟨k, S, supi, sqn, eK, eHX, hsrc, hsub, hk, -, huN⟩
      · exact .inl h
      · rw [hSHA, hSHA] at eHX
        have e := (node_inj eHX).2
        simp only [List.cons.injEq, and_true] at e
        exact .inr ⟨k, S, supi, sqn, eK, e, hsrc, hsub, hk, huN⟩
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_authResp_send_ac]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_authResp_send_ac, List.mem_singleton] at ha
      subst ha
      exact runOk_ne1 (by decide)
    · intro c hc
      simp only [seaf_receive_authResp_send_ac, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨inv_later' hle hK, pub_later hle h2, seafRes_later hle hres⟩
      · exact chanOk_of_pub (pub_later hle hcid) (pub_later hle (pair_pub (pub_publishable _ _)
          (triple_pub h2 (pair_pub hcs hid) hsn))) (fun x => pub_ne_tag (by decide) _ x)⟩

/-! ## The SEAF commits -/

theorem seaf_receive_aca_ok : RuleInvF seaf_receive_aca pubL := ⟨by
  intro σ hs fr tr _ htr _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_SEAF σ.tid σ.idSN (seaf_receive_aca.SNID σ fr)
    σ.conc_supi σ.idHN σ.RAND σ.RES_star σ.K_seaf σ.cid))) (by simp [seaf_receive_aca])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hK, hRES, hres⟩ : σ.K_seaf.Invariant tr ∧ σ.RES_star.Publishable tr ∧
      seafRes σ.idSN σ.idHN σ.RAND σ.RES_star σ.K_seaf tr := h1
  -- the commit's agreement: the `RES_star` of the HSS session is a UE's, or its key was revealed
  have hcl : scRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase ∨
      kRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase ∨
      ∃ k R Sq S supiU idHNU sqn j, σ.K_seaf = kseafF k R σ.idSN Sq ∧ srcAt tr.erase R (autn k R Sq) ∧
        subRel supiU idHNU k sqn tr.erase ∧
        ActionAt tr.erase j (LAction.user (Action.Running supiU σ.idSN
          ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", kseafF k R σ.idSN S⟫⟫)) ∧
        (srcAt tr.erase R (autn k R S) ∨
          ∃ j', ActionAt tr.erase j' (LAction.user (Action.Rev supiU ⟪pub "k", k⟫))) := by
    rcases hres with ⟨hsc, -⟩ | ⟨k, Sq, supi, sqn, eK, eRES, hsrc, hsub, hk, -⟩
    · exact .inl ⟨σ.idHN, hsc, by simp [honestIn, seaf_receive_aca]⟩
    · have hc := corrupt_of_canFlow hRES.2
      rw [eRES] at hc
      rcases resStar_corrupt hc with hp | hkc
      · obtain ⟨j, a', b', hj⟩ := hp
        obtain ⟨ri, hri, -, hrun⟩ := act_inv htr hj
        obtain ⟨k', R', sn', supiU, idHNU, sqnU, S, er, hsubU, hmem, hsrcU⟩ := hrun _ rfl
        obtain ⟨rfl, rfl, rfl⟩ := resStar_inj er
        refine .inr (.inr ⟨k, σ.RAND, Sq, S, supiU, idHNU, sqnU, j, eK, hsrc, subRel_prefix hsubU,
          ⟨ri, hri, hmem⟩, ?_⟩)
        rcases hsrcU with h | ⟨j', hj'⟩
        · exact .inl (srcAt_later (prefix_erase_le tr j) h)
        · exact .inr ⟨j', actionAt_later (prefix_erase_le tr j) hj'⟩
      · rw [hk.2.1] at hkc
        obtain ⟨j, -, hj⟩ := krev htr hsub hkc
        exact .inr (.inl ⟨σ.idHN, k, j, hj, by simp [honestIn, seaf_receive_aca]⟩)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [seaf_receive_aca, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact True.intro
    · exact runOk_ne1 (by decide)
    · exact runOk_ne1 (by decide)
    · exact runOk_ne1 (by decide)
    · exact True.intro
    · exact commitOk_ne2 (by decide)
    · exact commitOk_ne2 (by decide)
    · exact commitOk_ne2 (by decide)
    · -- `Commit(idSN, supi, <'SEAF','UE',<'K_seaf', K_seaf>>)`
      intro x hx
      obtain rfl := (pair_inj (triple_inj hx).2.2).2
      exact hcl
    · exact commitOk_ne3 (by decide)
    · exact commitOk_ne3 (by decide)
    · exact True.intro
    · exact True.intro
    · exact True.intro
  · intro c hc
    simp only [seaf_receive_aca, List.mem_singleton] at hc
    subst hc
    trivial
  · intro o ho
    simp only [seaf_receive_aca, List.mem_singleton] at ho
    subst ho
    rw [hf1]
    refine kdf_pub (by simp [isKdf]) (inv2 (inv_later' hle hK) (pub_publishable _ _).1) ?_
    rw [kdfLab_f1]
    exact .inr (.inl ⟨_, rfl, tr.length, σ.idSN, σ.supi,
      actionAt_of_loggedAt hlog (by simp [seaf_receive_aca])⟩)⟩

/-! ## The UE confirms the key -/

theorem ue_key_confirmation_ok : RuleInvF ue_key_confirmation pubL := RuleInv.toF ⟨by
  intro σ hs fr tr _ htr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root σ.idSN σ.K_seaf)))
    (by simp [ue_key_confirmation])
  have h2 := hprems (Prem.linear (LFact.In f1(σ.K_seaf, pub "SEAF"))) (by simp [ue_key_confirmation])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  obtain ⟨hltk, hK, R, S, eK, huN⟩ : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr ∧ σ.K_seaf.Invariant tr ∧
      ∃ R S, σ.K_seaf = kseafF σ.k R σ.idSN S ∧ uN S := h1
  have h2 : (f1(σ.K_seaf, pub "SEAF")).Publishable tr := h2
  -- the MAC `f1(K_seaf, 'SEAF')`: a SEAF ran on `K_seaf`, or `K_seaf` is corrupt
  have hcl : scRevH ((ue_key_confirmation.actions σ fr).map LAction.user) tr.erase ∨
      kRevH ((ue_key_confirmation.actions σ fr).map LAction.user) tr.erase ∨ seafRun tr.erase σ.K_seaf := by
    rcases macSeaf_corrupt (corrupt_of_canFlow h2.2) with h | h
    · exact .inr (.inr h)
    · rw [eK] at h
      rcases kseaf_known htr hltk.1 hltk.2.1 huN h with hsc | ⟨j, hj, -⟩
      · exact .inl ⟨σ.idSN, hsc, by simp [honestIn, ue_key_confirmation]⟩
      · exact .inr (.inl ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_key_confirmation]⟩)
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [ue_key_confirmation], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_key_confirmation, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact confOk_ne2 (by decide) | exact confOk_ne3 (by decide) | skip
    -- `CommitConf(supi, idSN, <'UE','SEAF',<'K_seaf', K_seaf>>)`
    intro x hx
    obtain rfl := (pair_inj (triple_inj hx).2.2).2
    exact ⟨⟨σ.k, R, S, σ.idHN, σ.sqn_root, eK, hltk.1, hltk.2.1, huN, by simp [honestIn, ue_key_confirmation]⟩,
      by simp [honestIn, ue_key_confirmation], by simp [honestIn, ue_key_confirmation], hcl⟩
  · intro o ho
    simp only [ue_key_confirmation, List.mem_singleton] at ho
    subst ho
    rw [hf1]
    refine kdf_pub (by simp [isKdf]) (inv2 (inv_later' hle hK) (pub_publishable _ _).1) ?_
    rw [kdfLab_f1]
    exact .inr (.inr ⟨_, rfl⟩)⟩

end «5G_aka».BB

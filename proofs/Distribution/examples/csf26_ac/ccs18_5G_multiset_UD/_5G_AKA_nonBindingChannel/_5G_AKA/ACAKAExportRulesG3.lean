/- Serving network rules, with flattened channel payloads.
Adapted from Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/_5G_AKA/AKARulesG3.lean for the printed rules. -/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAExportInvSetup

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».AE

/-! ## Helpers -/

/-- A publishable message whose tag is neither `aia` nor `aca` is a fine channel message (its parts are
    publishable). -/
theorem g3_chanOk_pub {A B m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr)
    (haia : ∀ R HX K AU, m ≠ ⟪pub "aia", ⟪R, HX, K, AU⟫⟫) (haca : ∀ s, m ≠ ⟪pub "aca", ⟪pub "confirm", s⟫⟫)
    (hac : ∀ r s n, m = ⟪pub "ac", ⟪r, s, n⟫⟫ → ∃ R K,
      (∃ j, ActionAt tr.erase j (LAction.user (Action.Running A B ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", K⟫⟫))) ∧
      (scRev tr.erase B ∨ aiaSrc R (SHA256(r, R)) K tr.erase)) :
    chanOk A B m tr := by
  refine ⟨hm.1, fun tr' hle _ => pub_later hle hm,
    ⟨fun r s n e => ?_, fun R HX K AU e => absurd e (haia R HX K AU), fun x e => ?_⟩,
    .inr ⟨fun R HX K AU e => absurd e (haia R HX K AU), fun s e => absurd e (haca s), hac⟩⟩
  · rw [e] at hm
    have h1 := tuple_args_publishableAC sig_knownAC rfl hm (by simp) (⟪r, s, n⟫) (by simp)
    exact tuple_args_publishableAC sig_knownAC rfl h1 (by simp) r (by simp)
  · rw [e] at hm
    exact tuple_args_publishableAC sig_knownAC rfl hm (by simp) x (by simp)

/-- Tags differ: the heads of two tuples. -/
theorem g3_head_ne {s t : String} (h : s ≠ t) {b b' : Bytes} {r r' : List Bytes} :
    tuple sig (pub s :: b :: r) ≠ tuple sig (pub t :: b' :: r') :=
  fun e => pub_ne h (tuple_head e)

/-- Second components differ. -/
theorem g3_second_ne {s t : String} (h : s ≠ t) {a a' : Bytes} {r r' : List Bytes} (hr : r ≠ []) (hr' : r' ≠ []) :
    tuple sig (a :: pub s :: r) ≠ tuple sig (a' :: pub t :: r') :=
  fun e => pub_ne h (tuple_12 hr hr' e).2

/-- Third components differ. -/
theorem g3_third_ne {s t : String} (h : s ≠ t) {a b a' b' c c' : Bytes} :
    (⟪a, b, pub s, c⟫ : Bytes) ≠ ⟪a', b', pub t, c'⟫ :=
  fun e => pub_ne h (tuple_third (r := [c]) (r' := [c']) (by simp) (by simp) e)

/-- `Running` of a tag other than `<'SEAF','UE','RES_star', _>`. -/
theorem g3_runOk_head {s : String} (h : s ≠ "SEAF") {b x y : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : runOk ⟪pub s, b, x, y⟫ acts tr :=
  fun _ e => absurd e (g3_head_ne h)

theorem g3_runOk_second {s : String} (h : s ≠ "UE") {a x y : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : runOk ⟪a, pub s, x, y⟫ acts tr :=
  fun _ e => absurd e (g3_second_ne h (by simp) (by simp))

/-- A commit `<'SEAF', t, …>` is not one of the UE/HSS commits that `commitOk` speaks of. -/
theorem g3_commit_ueHss {b x y z : Bytes} :
    ¬ ((⟪pub "SEAF", b, x, y⟫ : Bytes) = ⟪pub "HSS", pub "UE", ⟪pub "snname", z⟫⟫ ∨
      (⟪pub "SEAF", b, x, y⟫ : Bytes) = ⟪pub "HSS", pub "UE", ⟪pub "supi", z⟫⟫ ∨
      (⟪pub "SEAF", b, x, y⟫ : Bytes) = ⟪pub "UE", pub "HSS", ⟪pub "supi", z⟫⟫) := by
  rintro (e | e | e) <;> exact absurd e (g3_head_ne (by decide))

/-- A commit `<'SEAF','UE', …>` is not a `<'SEAF','HSS', …>` commit. -/
theorem g3_commit_seafUe {x y z : Bytes} :
    ¬ ((⟪pub "SEAF", pub "UE", x, y⟫ : Bytes) = ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", z⟫⟫ ∨
      (⟪pub "SEAF", pub "UE", x, y⟫ : Bytes) = ⟪pub "SEAF", pub "HSS", ⟪pub "supi", z⟫⟫) := by
  rintro (e | e) <;> exact absurd e (g3_second_ne (by decide) (by simp) (by simp))

/-- `commitOk` of a `<'SEAF','UE', x, y>` commit of the SEAF with the UE `b`: from the UE's
    `Running(b, a, <'SEAF','UE','supi', b>)`, a reveal of a key or a compromise of channels of an honest party
    of the event (`y = b` for the `supi` commit). -/
theorem g3_commitOk_seafUe {a b x y : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (hu : (∃ j, ActionAt tr j (LAction.user (Action.Running b a ⟪pub "SEAF", pub "UE", pub "supi", b⟫))) ∨
      kRevH acts tr ∨ scRevH acts tr) (hx : x = pub "supi" → y = b) :
    commitOk a b ⟪pub "SEAF", pub "UE", x, y⟫ acts tr := by
  refine ⟨fun _ h => absurd h g3_commit_ueHss, fun _ h => absurd h g3_commit_seafUe, fun y' hy => ?_,
    fun _ h => absurd h (g3_head_ne (by decide)), fun _ h => absurd h (g3_head_ne (by decide)),
    fun _ h _ => absurd h (g3_head_ne (by decide))⟩
  have e : [pub "SEAF", pub "UE", ⟪x, y⟫] = [pub "SEAF", pub "UE", y'] :=
    tuple_inj_of_free pair_free (by simp)
      (show tuple sig [pub "SEAF", pub "UE", ⟪x, y⟫] = tuple sig [pub "SEAF", pub "UE", y'] from hy)
  simp only [List.cons.injEq, and_true, true_and] at e
  subst e
  rcases hu with ⟨j, hj⟩ | hu
  · refine .inl ⟨fun z hz => ?_, _, j, hj⟩
    have hxz := tuple_inj_of_free pair_free (by simp)
      (show tuple sig [x, y] = tuple sig [pub "supi", z] from hz)
    simp only [List.cons.injEq, and_true] at hxz
    obtain ⟨rfl, -⟩ := hxz
    obtain rfl := hx rfl
    exact ⟨j, hj⟩
  · exact .inr hu

/-- `commitOk` of a `<'SEAF','HSS', l, v>` commit, from `Running(b, a, t)` or a compromise of an honest
    party's channels. -/
theorem g3_commitOk_seafHss {a b l v : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (h : (∃ j, ActionAt tr j (LAction.user (Action.Running b a ⟪pub "SEAF", pub "HSS", l, v⟫))) ∨ scRevH acts tr) :
    commitOk a b ⟪pub "SEAF", pub "HSS", l, v⟫ acts tr :=
  ⟨fun _ h' => absurd h' g3_commit_ueHss, fun _ _ => h,
    fun _ h' => absurd h' (g3_second_ne (by decide) (by simp) (by simp)), fun _ h' => absurd h' (g3_head_ne (by decide)),
    fun _ h' => absurd h' (g3_head_ne (by decide)), fun _ h' _ => absurd h' (g3_head_ne (by decide))⟩

/-! ## The obligations -/

theorem seaf_receive_attachReq_send_air_ok : RuleInvF seaf_receive_attachReq_send_air pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.SEAF σ.idSN σ.SNID))) (by simp [seaf_receive_attachReq_send_air])
    have h2 := hprems (Prem.linear (LFact.In ⟪σ.conc_supi, σ.idHN⟫)) (by simp [seaf_receive_attachReq_send_air])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : σ.SNID = snid σ.idSN ∧ σ.idSN.Publishable tr := h1
    refine ⟨by simp [eventInv_mkInstance, seaf_receive_attachReq_send_air, ActInv.inv],
      fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_attachReq_send_air]⟩⟩
    have hcs := pub_later hle (tuple_args_publishableAC sig_knownAC rfl h2 (by simp) σ.conc_supi (by simp))
    have hhn := pub_later hle (tuple_args_publishableAC sig_knownAC rfl h2 (by simp) σ.idHN (by simp))
    have hsn := pub_later hle h1.2
    have hsnid : σ.SNID.Publishable tr' := by
      rw [h1.1]; exact tuple_pub (by simp) (by simp [pub_publishable, hsn])
    intro c hc
    simp only [seaf_receive_attachReq_send_air, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h1.1, hsn, hcs, hhn⟩
    · have hm : (⟪pub "air", ⟪σ.conc_supi, σ.idHN⟫, σ.SNID⟫ : Bytes).Publishable tr' :=
        tuple_pub (by simp) (by simp [pub_publishable, hsnid, pub_later hle h2])
      exact g3_chanOk_pub hm (fun _ _ _ _ => g3_head_ne (by decide)) (fun _ => g3_head_ne (by decide))
        (fun _ _ _ e => absurd e (g3_head_ne (by decide)))⟩

theorem seaf_receive_aia_send_authReq_ok : RuleInvF seaf_receive_aia_send_authReq pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN)))
      (by simp [seaf_receive_aia_send_authReq])
    have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.idHN σ.idSN
      ⟪pub "aia", σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫))) (by simp [seaf_receive_aia_send_authReq])
    simp only [Prem.fact, stateInv_user] at h1 h2
    obtain ⟨e1, h11, h12, h13⟩ := h1
    have h2 : chanOk σ.idHN σ.idSN ⟪pub "aia", ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫⟫ tr := h2
    obtain ⟨hR, hAU⟩ := h2.2.2.1.2.1 _ _ _ _ rfl
    have hi := tuple_args_InvariantAC sig_knownAC rfl (xs := [pub "aia", ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫]) h2.1
      (⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫) (by simp)
    have hHX := tuple_args_InvariantAC sig_knownAC rfl (xs := [σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN]) hi σ.HXRES_star
      (by simp)
    have hK := tuple_args_InvariantAC sig_knownAC rfl (xs := [σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN]) hi σ.K_seaf
      (by simp)
    have haia : aiaOk σ.idSN σ.idHN σ.K_seaf tr := by
      refine ⟨hK, h2.2.2.2.imp (fun ⟨hr, hp⟩ => ⟨hr, ?_⟩) (fun hh => (hh.1 _ _ _ _ rfl).1)⟩
      have h4 := tuple_args_publishableAC sig_knownAC rfl (xs := [pub "aia", ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫])
        hp (by simp) ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫ (by simp)
      exact tuple_args_publishableAC sig_knownAC rfl (xs := [σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN]) h4 (by simp)
        σ.K_seaf (by simp)
    have hsrc : scRev tr.erase σ.idHN ∨ aiaSrc σ.RAND σ.HXRES_star σ.K_seaf tr.erase :=
      h2.2.2.2.imp (·.1) (fun hh => (hh.1 _ _ _ _ rfl).2)
    refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_aia_send_authReq, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · trivial
      · exact g3_runOk_head (by decide)
    · intro c hc
      simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at hc
      subst hc
      obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
      exact ⟨e1, pub_later hle h11, pub_later hle h12, pub_later hle h13, pub_later hle hR, inv_later' hle hHX,
        aiaOk_later hle haia, ⟨j, hj _ (by simp [seaf_receive_aia_send_authReq, printed_flat])⟩,
        hsrc.imp (scRev_later (erase_later hle)) (aiaSrc_later (erase_later hle))⟩
    · intro o ho
      simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at ho
      subst ho
      have hsnid : σ.SNID.Publishable tr' := by
        rw [e1]; exact tuple_pub (by simp) (by simp [pub_publishable, pub_later hle h11])
      exact tuple_pub (by simp) (by simp [pub_later hle hR, pub_later hle hAU, hsnid])⟩

theorem seaf_receive_authResp_send_ac_ok : RuleInvF seaf_receive_authResp_send_ac pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      SHA256(σ.RES_star, σ.RAND) σ.K_seaf))) (by simp [seaf_receive_authResp_send_ac])
    have h2 := hprems (Prem.linear (LFact.In σ.RES_star)) (by simp [seaf_receive_authResp_send_ac])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    obtain ⟨e1, h11, h12, h13, h14, -, h16, ⟨jK, hjK⟩, hsrc⟩ := h1
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_authResp_send_ac]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_authResp_send_ac, List.mem_singleton] at ha
      subst ha
      exact g3_runOk_head (by decide)
    · intro c hc
      simp only [seaf_receive_authResp_send_ac, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨e1, pub_later hle h11, pub_later hle h12, pub_later hle h13, pub_later hle h14, pub_later hle h2,
          aiaOk_later hle h16⟩
      · have hsnid : σ.SNID.Publishable tr' := by
          rw [e1]; exact tuple_pub (by simp) (by simp [pub_publishable, pub_later hle h11])
        have hm : (⟪pub "ac", σ.RES_star, ⟪σ.conc_supi, σ.idHN⟫, σ.SNID⟫ : Bytes).Publishable tr' :=
          tuple_pub (by simp) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨pub_publishable _ _, pub_later hle h2,
              tuple_pub (by simp) (by simp [pub_later hle h12, pub_later hle h13]), hsnid⟩)
        refine g3_chanOk_pub hm (fun _ _ _ _ => g3_head_ne (by decide)) (fun _ => g3_head_ne (by decide))
          (fun r s n e => ?_)
        have e' : (⟪pub "ac", σ.RES_star, ⟪σ.conc_supi, σ.idHN⟫, σ.SNID⟫ : Bytes) = ⟪pub "ac", r, s, n⟫ := e
        obtain ⟨-, rfl, -, -⟩ := tuple4_inj e'
        exact ⟨σ.RAND, σ.K_seaf, ⟨jK, actionAt_later (erase_later hle) hjK⟩,
          hsrc.imp (scRev_later (erase_later hle)) (aiaSrc_later (erase_later hle))⟩⟩

theorem seaf_receive_aca_ok : RuleInvF seaf_receive_aca pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_SEAF σ.tid σ.idSN ⟪pub "5G", σ.idSN⟫ σ.conc_supi σ.idHN
      σ.RAND σ.RES_star σ.K_seaf))) (by simp [seaf_receive_aca])
    have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.idHN σ.idSN ⟪pub "aca", pub "confirm", σ.supi⟫)))
      (by simp [seaf_receive_aca])
    simp only [Prem.fact, stateInv_user] at h1 h2
    obtain ⟨-, -, -, -, -, -, haia⟩ := h1
    have h2 : chanOk σ.idHN σ.idSN ⟪pub "aca", ⟪pub "confirm", σ.supi⟫⟫ tr := h2
    -- the SUPI that the SEAF received
    have haca : acaOk σ.idSN σ.idHN σ.supi tr := by
      refine ⟨?_, h2.2.2.2.imp (·.1) (fun hh => hh.2.1 σ.supi rfl)⟩
      have hi := tuple_args_InvariantAC sig_knownAC rfl (xs := [pub "aca", ⟪pub "confirm", σ.supi⟫]) h2.1
        (⟪pub "confirm", σ.supi⟫) (by simp)
      exact tuple_args_InvariantAC sig_knownAC rfl (xs := [pub "confirm", σ.supi]) hi σ.supi (by simp)
    have hH : honestIn σ.idHN ((seaf_receive_aca.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_receive_aca]
    have hS : honestIn σ.supi ((seaf_receive_aca.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_receive_aca]
    have hN : honestIn σ.idSN ((seaf_receive_aca.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_receive_aca]
    -- the agreements on `K_seaf` and the SUPI with the HSS
    have hK : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", pub "K_seaf", σ.K_seaf⟫))) ∨
        scRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase := by
      rcases haia.2 with ⟨hr, -⟩ | hk
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl hk.1
    have hU : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", pub "supi", σ.supi⟫))) ∨
        scRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase := by
      rcases haca.2 with hr | ha
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl ha.1
    -- the agreement with the UE on the SUPI (the HSS's confirmation)
    have hUE : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.supi σ.idSN
        ⟪pub "SEAF", pub "UE", pub "supi", σ.supi⟫))) ∨
        kRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase ∨
        scRevH ((seaf_receive_aca.actions σ fr).map LAction.user) tr.erase := by
      rcases haca.2 with hr | ⟨-, -, hu⟩
      · exact .inr (.inr ⟨σ.idHN, hr, hH⟩)
      · rcases hu with ⟨j, hj⟩ | ⟨j, k, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr (.inl ⟨σ.supi, k, j, hj, hS⟩)
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_aca, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · exact g3_runOk_head (by decide)
      · exact g3_runOk_head (by decide)
      · -- `Secret(<'SEAF', idSN>, 'key', K_seaf)`
        refine ⟨fun e => absurd e (pub_ne (by decide)), fun _ => ⟨haia.1, ?_⟩, fun e => absurd e (pub_ne (by decide))⟩
        rcases haia.2 with ⟨hr, -⟩ | ⟨-, k, R, s, supi, sqn, e, hsub, hk, hsnid, hs, hnp, -⟩
        · exact .inl ⟨σ.idHN, hr, hH⟩
        · exact .inr ⟨k, R, σ.idSN, s, supi, σ.idHN, sqn, e, hsub, hk, hN, hH, hsnid, hs, hnp⟩
      · -- `Secret(<'SEAF', idSN>, 'supi', supi)`
        refine ⟨fun e => absurd e (pub_ne (by decide)), fun e => absurd e (pub_ne (by decide)), fun _ => ⟨haca.1, ?_⟩⟩
        rcases haca.2 with hr | ⟨-, ⟨k, sqn, hsub, hsupi⟩, -⟩
        · exact .inl ⟨σ.idHN, hr⟩
        · exact .inr ⟨σ.idHN, k, sqn, hsub, hsupi, hS, hH⟩
      · exact g3_commitOk_seafHss hK
      · exact g3_commitOk_seafHss hU
      · refine ⟨fun _ h' => absurd h' g3_commit_ueHss, fun x h' => ?_,
          fun _ h' => absurd h' (g3_second_ne (by decide) (by simp) (by simp)), fun _ h' => absurd h' (g3_head_ne (by decide)),
          fun _ h' => absurd h' (g3_head_ne (by decide)), fun _ h' _ => absurd h' (g3_head_ne (by decide))⟩
        rcases h' with e | e <;> exact absurd e (g3_third_ne (by decide))
      · exact g3_commitOk_seafUe hUE (fun e => absurd e (pub_ne (by decide)))
      · exact g3_commitOk_seafUe hUE (fun _ => rfl)
      · exact g3_commitOk_seafUe hUE (fun e => absurd e (pub_ne (by decide)))
      · trivial
      · trivial
      · trivial
    · intro c hc
      simp only [seaf_receive_aca, List.mem_singleton] at hc
      subst hc
      exact ⟨aiaOk_later hle haia, acaOk_later hle haca⟩
    · intro o ho
      simp only [seaf_receive_aca, List.mem_singleton] at ho
      subst ho
      rw [hf1]
      refine mac_publishable role_f1 (by decide) (inv_later' hle haia.1) (pub_publishable "SEAF" tr').1 ?_
      rcases haia.2 with ⟨-, hp⟩ | ⟨-, k, R, s, supi, sqn, e, hsub, -, -, -, -, j, hj, hjK⟩
      · exact .inr (pub_later hle hp)
      · refine .inl ⟨fun a b e' => absurd e'.symm (pair_ne_pub _ _ _), fun _ => ⟨k, R, σ.idSN, s, e, ?_⟩⟩
        obtain ⟨p, e1, e2, -, hsa⟩ := hsub
        exact ⟨j, σ.idHN, supi, p, e1, e2, ⟨p + 3, actionAt_later (erase_later hle) hsa⟩,
          actionAt_later (erase_later hle) hj, actionAt_later (erase_later hle) hjK⟩⟩

theorem seaf_key_confirmation_check_ok : RuleInvF seaf_key_confirmation_check pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      σ.RES_star σ.K_seaf σ.supi))) (by simp [seaf_key_confirmation_check])
    simp only [Prem.fact, stateInv_user] at h1
    obtain ⟨haia, haca⟩ := h1
    have hH : honestIn σ.idHN ((seaf_key_confirmation_check.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_key_confirmation_check]
    have hS : honestIn σ.supi ((seaf_key_confirmation_check.actions σ fr).map LAction.user) := by
      simp [honestIn, seaf_key_confirmation_check]
    have hUE : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.supi σ.idSN
        ⟪pub "SEAF", pub "UE", pub "supi", σ.supi⟫))) ∨
        kRevH ((seaf_key_confirmation_check.actions σ fr).map LAction.user) tr.erase ∨
        scRevH ((seaf_key_confirmation_check.actions σ fr).map LAction.user) tr.erase := by
      rcases haca.2 with hr | ⟨-, -, hu⟩
      · exact .inr (.inr ⟨σ.idHN, hr, hH⟩)
      · rcases hu with ⟨j, hj⟩ | ⟨j, k, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr (.inl ⟨σ.supi, k, j, hj, hS⟩)
    refine ⟨?_, fun _ _ _ _ => ⟨by simp [seaf_key_confirmation_check], by simp [seaf_key_confirmation_check]⟩⟩
    rw [eventInv_mkInstance]
    intro a ha
    simp only [seaf_key_confirmation_check, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨g3_commitOk_seafHss ?_, fun _ e => absurd e (g3_head_ne (by decide))⟩
      rcases haia.2 with ⟨hr, -⟩ | hk
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl hk.1
    · refine ⟨g3_commitOk_seafHss ?_, fun _ e => absurd e (g3_head_ne (by decide))⟩
      rcases haca.2 with hr | ha
      · exact .inr ⟨σ.idHN, hr, hH⟩
      · exact .inl ha.1
    · exact ⟨g3_commitOk_seafUe hUE (fun e => absurd e (pub_ne (by decide))), fun _ e => absurd e (g3_head_ne (by decide))⟩
    · exact ⟨g3_commitOk_seafUe hUE (fun _ => rfl), fun _ e => absurd e (g3_head_ne (by decide))⟩
    · trivial
    · trivial
    · trivial
    · trivial⟩

end «5G_aka».AE

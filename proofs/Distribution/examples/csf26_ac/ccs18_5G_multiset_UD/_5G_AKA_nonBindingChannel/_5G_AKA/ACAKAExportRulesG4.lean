/- Home network rules. Reassociate the printed tuples and normalize the mask before checking the channel and source facts.
Adapted from Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/_5G_AKA/AKARulesG4.lean for the printed rules. -/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAExportInvSetup

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».AE

/-! ## Helpers -/

/-- Two subscriptions with one key have one SUPI (positions). -/
theorem g4_subRel_supi {s s' h h' k q q' : Bytes} {tr tr' : ExecTrace} (h1 : subRel s h k q tr)
    (h2 : subRel s' h' k q' tr') : s = s' := by
  obtain ⟨p, rfl, e1, -, -⟩ := h1
  obtain ⟨p', rfl, e2, -, -⟩ := h2
  have := freshAt_inj (e1.symm.trans e2)
  rw [show p = p' by omega]

/-- The event of a `Subscribe` has one `Subscribe`. -/
theorem g4_sub_unique {tr : ProofTrace} (htr : tr.Invariant) {s h h' : Bytes} {i : Nat}
    (h1 : ActionAt tr.erase i (LAction.user (Action.Subscribe s h)))
    (h2 : ActionAt tr.erase i (LAction.user (Action.Subscribe s h'))) : h = h' := by
  obtain ⟨ri, hri, -, hinv⟩ := act_inv htr h1
  obtain ⟨ri', hri', hm'⟩ := h2
  obtain rfl := eventLoggedAt_unique hri hri'
  obtain ⟨-, sqn, hacts⟩ := hinv
  rw [hacts] at hm'
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, List.not_mem_nil, or_false] at hm'
  rcases hm' with ⟨-, rfl⟩ | h
  · rfl
  · cases h

/-- Two subscriptions with one key, in one trace: one SUPI and one home network. -/
theorem g4_subRel_same {tr : ProofTrace} (htr : tr.Invariant) {s s' h h' k q q' : Bytes}
    (h1 : subRel s h k q tr.erase) (h2 : subRel s' h' k q' tr.erase) : s = s' ∧ h = h' := by
  obtain ⟨p, rfl, e1, -, a1⟩ := h1
  obtain ⟨p', rfl, e2, -, a2⟩ := h2
  obtain rfl : p = p' := by have := freshAt_inj (e1.symm.trans e2); omega
  exact ⟨rfl, g4_sub_unique htr a1 a2⟩

theorem g4_subRel_up {tr : ProofTrace} {j : Nat} {s h k q : Bytes} (h1 : subRel s h k q (tr.prefix j).erase) :
    subRel s h k q tr.erase := subRel_later (prefix_erase_le tr j) h1

/-- `RES_star` determines its key, `RAND` and serving network. -/
theorem g4_resStar_inj {k R sn k' R' sn' : Bytes} (e : resStar k R sn = resStar k' R' sn') :
    k = k' ∧ R = R' ∧ sn = sn' := by
  have e' : node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, f2(k, R), R⟫] =
      node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
    rw [← hKDF, ← hKDF]; exact e
  have ea := (node_inj e').2
  simp only [List.cons.injEq, and_true] at ea
  have e1 := tuple_inj_of_free pair_free (by simp) ea.1
  simp only [List.cons.injEq, and_true] at e1
  rw [hf3, hf3] at e1
  have e3 := (node_inj e1.1).2
  simp only [List.cons.injEq, and_true] at e3
  have e2 := tuple_inj_of_free pair_free (by simp) ea.2
  simp only [List.cons.injEq, and_true] at e2
  have e4 := tuple_inj_of_free pair_free (by simp) e2.1
  simp only [List.cons.injEq, and_true, true_and] at e4
  exact ⟨e3.1, e3.2, e4⟩

/-- **The HSS's agreement with a UE**: a publishable `RES_star` of a subscription's key was published by
    the UE of that subscription, with the HSS's serving network, or the key was revealed by its SUPI. -/
theorem g4_ue_agree {tr : ProofTrace} (htr : tr.Invariant) {idHN supi idSN k sqn RAND : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hk : kOk k tr) (hp : (resStar k RAND idSN).Publishable tr) :
    (∃ j, ActionAt tr.erase j (LAction.user (Action.Running supi idHN ⟪pub "HSS", pub "UE", ⟪pub "snname", idSN⟫⟫)) ∧
      ActionAt tr.erase j (LAction.user (Action.Running supi idHN ⟪pub "HSS", pub "UE", ⟪pub "supi", supi⟫⟫)) ∧
      ActionAt tr.erase j (LAction.user (Action.Running supi idSN ⟪pub "SEAF", pub "UE", ⟪pub "supi", supi⟫⟫)) ∧
      ∃ S, ActionAt tr.erase j (LAction.user (Action.Running supi idHN
          ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", kseaf k RAND idSN (xor(S, f5(k, RAND)))⟫⟫)) ∧
        ((∃ j1, ActionAt tr.erase j1
            (LAction.user (Action.Src RAND ⟪xor(S, f5(k, RAND)), f1(k, ⟪S, RAND⟫)⟫))) ∨
          ∃ j1, ActionAt tr.erase j1 (LAction.user (Action.Rev supi ⟪pub "k", k⟫)))) ∨
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) := by
  have hc := corrupt_of_canFlow hp.2
  rcases resStar_corrupt hc with ⟨j, a, b, hj⟩ | hkc
  · obtain ⟨ri, hri, -, hinv⟩ := act_inv htr hj
    have hinv : runOk _ ri.actions (tr.prefix j).erase := hinv
    obtain ⟨k', R', sn', supi', idHN', sqn', e, hsub', m1, m2, m3, S, m4, m5⟩ := hinv _ rfl
    obtain ⟨rfl, rfl, rfl⟩ := g4_resStar_inj e
    obtain ⟨rfl, rfl⟩ := g4_subRel_same htr hsub (g4_subRel_up hsub')
    have hup := Trace.erase.mono _ _ (Trace.prefix_le tr j)
    exact .inl ⟨j, ⟨ri, hri, m1⟩, ⟨ri, hri, m2⟩, ⟨ri, hri, m3⟩, S, ⟨ri, hri, m4⟩,
      m5.imp (fun ⟨j1, h⟩ => ⟨j1, actionAt_later hup h⟩) (fun ⟨j1, h⟩ => ⟨j1, actionAt_later hup h⟩)⟩
  · rw [hk.2.1] at hkc
    obtain ⟨j, X, hj⟩ := hkc
    obtain ⟨ri, hri, -, hinv⟩ := act_inv htr hj
    have hinv : revOk X _ ri.actions (tr.prefix j).erase := hinv
    obtain ⟨supi', idHN', sqn', hsub', m1, -⟩ := hinv.1 k rfl
    obtain rfl := g4_subRel_supi hsub' hsub
    exact .inr ⟨j, ri, hri, m1⟩

theorem g4_ne_k_key : pub "key" ≠ pub "k" := pub_ne (by decide)
theorem g4_ne_k_supi : pub "supi" ≠ pub "k" := pub_ne (by decide)
theorem g4_ne_key_supi : pub "supi" ≠ pub "key" := pub_ne (by decide)

/-- Flat printed tags against the nested tags of the setup. -/
theorem g4_tag_ne {a b c a' b' c' : String} (h : a ≠ a' ∨ b ≠ b' ∨ c ≠ c') (x y : Bytes) :
    (⟪pub a, pub b, pub c, x⟫ : Bytes) ≠ ⟪pub a', pub b', ⟪pub c', y⟫⟫ := by
  intro e
  have e' : (⟪pub a, pub b, pub c, x⟫ : Bytes) = ⟪pub a', pub b', pub c', y⟫ := e
  obtain ⟨e1, e2, e3, -⟩ := tuple4_inj e'
  rcases h with h | h | h
  · exact h (pub_inj e1)
  · exact h (pub_inj e2)
  · exact h (pub_inj e3)

/-- A publishable value from a corrupt label. -/
theorem g4_pub_of_corrupt {x : Bytes} {tr : ProofTrace} {L : Label} (hi : x.Invariant tr) (hl : x.label tr = L)
    (hc : L.IsCorrupt tr.erase) : x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun tr3 hle3 _ => L.isCorrupt_mono _ _ hle3 hc⟩

theorem g4_kdf_inv {c : String} (hc : AppRoles.role c = some .kdf) (hcr : c ∉ reserved) {a b : Bytes}
    {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) : (node c [a, b]).Invariant tr := by
  refine (node_Invariant_kdf hc hcr _ _).2 ?_
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

theorem g4_f5_pub {k R : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr) :
    (f5(k, R)).Publishable tr := by
  rw [hf5]
  refine g4_pub_of_corrupt (g4_kdf_inv role_f5 (by decide) hk hR) rfl ?_
  rw [node_label_kdf role_f5 (by decide)]
  change ((kdfLab "f5" _).join _).IsCorrupt _
  rw [kdfLab_pub (.inl rfl)]
  simp only [Label.isCorrupt_join]
  exact .inl (Label.isCorrupt_pub _)

theorem g4_xor_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (xor(a, b)).Publishable tr := by
  rw [xor2]
  exact mkXor_publishable (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)

theorem g4_pair_inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (⟪a, b⟫ : Bytes).Invariant tr :=
  tuple_InvariantAC sig_knownAC rfl (by simp) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)

/-- The invariant of `K_seaf`. -/
theorem g4_kseaf_inv {k R sn s : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : (snid sn).Invariant tr) (hs : s.Invariant tr) : (kseaf k R sn s).Invariant tr := by
  show (KDF(KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn)).Invariant tr
  rw [hKDF, hKDF, hf3, hf4]
  exact g4_kdf_inv role_KDF (by decide)
    (g4_kdf_inv role_KDF (by decide) (g4_pair_inv (g4_kdf_inv role_f3 (by decide) hk hR)
      (g4_kdf_inv role_f4 (by decide) hk hR)) (g4_pair_inv hsn hs)) hsn

theorem g4_snid_pub {sn : Bytes} {tr : ProofTrace} (h : sn.Publishable tr) : (snid sn).Publishable tr :=
  tuple_pub (by simp) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact pub_publishable _ _
    · exact h)

/-- `commitOk` holds for a flat printed tag that none of its clauses names. -/
theorem g4_commit_flat {A B y : Bytes} {a b c : String} {acts : List (LAction Action)} {tr : ExecTrace}
    (h1 : (a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "snname") ∧ (a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "supi") ∧
      (a ≠ "UE" ∨ b ≠ "HSS" ∨ c ≠ "supi"))
    (h2 : (a ≠ "SEAF" ∨ b ≠ "HSS" ∨ c ≠ "K_seaf") ∧ (a ≠ "SEAF" ∨ b ≠ "HSS" ∨ c ≠ "supi"))
    (h3 : a ≠ "SEAF" ∨ b ≠ "UE") (h4 : a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "K_seaf")
    (h5 : a ≠ "HSS" ∨ b ≠ "SEAF" ∨ c ≠ "K_seaf") (h6 : a ≠ "UE" ∨ b ≠ "HSS" ∨ c ≠ "snname") :
    commitOk A B ⟪pub a, pub b, pub c, y⟫ acts tr := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun y' hy => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx _ => ?_⟩ <;>
    exfalso
  · rcases hx with hx | hx | hx
    · exact g4_tag_ne h1.1 _ _ hx
    · exact g4_tag_ne h1.2.1 _ _ hx
    · exact g4_tag_ne h1.2.2 _ _ hx
  · rcases hx with hx | hx
    · exact g4_tag_ne h2.1 _ _ hx
    · exact g4_tag_ne h2.2 _ _ hx
  · rcases h3 with h | h
    · exact pub_ne h (tuple_head hy)
    · exact pub_ne h (tuple_12 (r := [pub c, y]) (r' := [y']) (by simp) (by simp) hy).2
  · exact g4_tag_ne h4 _ _ hx
  · exact g4_tag_ne h5 _ _ hx
  · exact g4_tag_ne h6 _ _ hx

/-- `commitOk` for a flat `<'HSS','UE', c, y>` tag whose agreement holds or whose key was revealed. -/
theorem g4_commit_hss_ue {A B y : Bytes} {c : String} {acts : List (LAction Action)} {tr : ExecTrace}
    (hc : c ≠ "K_seaf")
    (h : (∃ j, ActionAt tr j (LAction.user (Action.Running B A ⟪pub "HSS", pub "UE", pub c, y⟫))) ∨ kRevH acts tr) :
    commitOk A B ⟪pub "HSS", pub "UE", pub c, y⟫ acts tr := by
  refine ⟨fun x _ => h, fun x hx => ?_, fun y' hy => absurd (tuple_head hy) (pub_ne (by decide)),
    fun x hx => absurd hx (g4_tag_ne (.inr (.inr hc)) _ _), fun x hx => absurd hx (g4_tag_ne (.inr (.inl (by decide))) _ _),
    fun x hx _ => absurd (tuple_head hx) (pub_ne (by decide))⟩
  exfalso
  rcases hx with hx | hx
  · exact g4_tag_ne (.inl (by decide)) _ _ hx
  · exact g4_tag_ne (.inl (by decide)) _ _ hx

/-- `commitOk` for a nested tag that none of its clauses names. -/
theorem g4_commit_nest {A B y : Bytes} {a b c : String} {acts : List (LAction Action)} {tr : ExecTrace}
    (h1 : (a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "snname") ∧ (a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "supi") ∧
      (a ≠ "UE" ∨ b ≠ "HSS" ∨ c ≠ "supi"))
    (h2 : (a ≠ "SEAF" ∨ b ≠ "HSS" ∨ c ≠ "K_seaf") ∧ (a ≠ "SEAF" ∨ b ≠ "HSS" ∨ c ≠ "supi"))
    (h3 : a ≠ "SEAF" ∨ b ≠ "UE") (h4 : a ≠ "HSS" ∨ b ≠ "UE" ∨ c ≠ "K_seaf")
    (h5 : a ≠ "HSS" ∨ b ≠ "SEAF" ∨ c ≠ "K_seaf") (h6 : a ≠ "UE" ∨ b ≠ "HSS" ∨ c ≠ "snname") :
    commitOk A B ⟪pub a, pub b, ⟪pub c, y⟫⟫ acts tr := g4_commit_flat (y := y) h1 h2 h3 h4 h5 h6

/-- `g4_commit_hss_ue` for a nested tag. -/
theorem g4_commit_hss_ue_nest {A B y : Bytes} {c : String} {acts : List (LAction Action)} {tr : ExecTrace}
    (hc : c ≠ "K_seaf")
    (h : (∃ j, ActionAt tr j (LAction.user (Action.Running B A ⟪pub "HSS", pub "UE", ⟪pub c, y⟫⟫))) ∨ kRevH acts tr) :
    commitOk A B ⟪pub "HSS", pub "UE", ⟪pub c, y⟫⟫ acts tr := g4_commit_hss_ue (y := y) hc h

/-- The value of a nested tag. -/
theorem g4_tag_val {a b c : String} {x y : Bytes}
    (h : (⟪pub a, pub b, ⟪pub c, x⟫⟫ : Bytes) = ⟪pub a, pub b, ⟪pub c, y⟫⟫) : x = y := by
  have e : (⟪pub a, pub b, pub c, x⟫ : Bytes) = ⟪pub a, pub b, pub c, y⟫ := h
  exact (tuple4_inj e).2.2.2

/-- Pairs are injective. -/
theorem g4_pair_inj {a b c d : Bytes} (h : (⟪a, b⟫ : Bytes) = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj_of_free pair_free (xs := [a, b]) (ys := [c, d]) (by simp) h
  simpa using this

theorem hss_receive_ac_send_aca_ok : RuleInvF hss_receive_ac_send_aca pubL := ⟨by
  intro σ hs fr tr hwf htr hfr hpos _ hprems
  have h1 := hprems _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
  have h2 := hprems _ (List.getElem_mem (n := 1) (by simp [hss_receive_ac_send_aca]))
  simp only [hss_receive_ac_send_aca, List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact, stateInv_user] at h1 h2
  have h1 : hssOk σ.idHN σ.supi σ.idSN (snid σ.idSN) σ.k σ.Sqn σ.XRES_star σ.RAND σ.sqn_root tr ∧
      σ.suci.Publishable tr := h1
  have h2 : chanOk σ.idSN σ.idHN ⟪pub "ac", ⟪σ.XRES_star, σ.suci, snid σ.idSN⟫⟫ tr := h2
  obtain ⟨⟨⟨hsub, hk, hsupi, hsqn, hhn⟩, -, hx, hR, hRf, hSqn, hsn, hnp, hrun, hsrcH⟩, hsuci⟩ := h1
  have hX : σ.XRES_star.Publishable tr := h2.2.2.1.1 _ _ _ rfl
  rw [hx] at hX
  have hsP : (xor(σ.Sqn, f5(σ.k, σ.RAND))).Publishable tr := g4_xor_pub hSqn (g4_f5_pub hk.1 hR.1)
  have hsnid := g4_snid_pub hsn
  have hKI := g4_kseaf_inv hk.1 hR.1 hsnid.1 hsP.1
  have agree := g4_ue_agree htr hsub hk hX
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [hss_receive_ac_send_aca]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [hss_receive_ac_send_aca, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- HSS_End
    · trivial
    -- Secret key
    · refine ⟨fun h => absurd h g4_ne_k_key, fun _ => ⟨hKI, .inr ⟨σ.k, σ.RAND, σ.idSN, _, σ.supi, σ.idHN, σ.sqn_root,
        rfl, hsub, hk, by simp [honestIn, hss_receive_ac_send_aca], by simp [honestIn, hss_receive_ac_send_aca], hsnid, hsP, hnp⟩⟩, fun h => absurd h (Ne.symm g4_ne_key_supi)⟩
    -- Secret supi
    · exact ⟨fun h => absurd h g4_ne_k_supi, fun h => absurd h g4_ne_key_supi,
        fun _ => ⟨hsupi.1, .inr ⟨σ.idHN, σ.k, σ.sqn_root, hsub, hsupi, by simp [honestIn, hss_receive_ac_send_aca], by simp [honestIn, hss_receive_ac_send_aca]⟩⟩⟩
    -- Secret k
    · exact ⟨fun _ => ⟨σ.supi, σ.idHN, σ.sqn_root, hsub, by simp [honestIn, hss_receive_ac_send_aca], hk⟩,
        fun h => absurd h.symm g4_ne_k_key, fun h => absurd h.symm g4_ne_k_supi⟩
    -- Commit(idHN, idSN, <'HSS','SEAF','K_seaf', …>): the SEAF's `Running` on the `K_seaf` of the `aia` whose
    -- `RAND` its `ac` names, with that `aia`'s counter
    · refine ⟨fun x hz => ?_, fun x hz => ?_, fun y' hy => ?_,
        fun x hz => absurd hz (g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inr (.inl (by decide))) _ _),
        fun x hz => ?_,
        fun x hz _ => absurd hz (g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inl (by decide)) _ _)⟩
      · exfalso
        rcases hz with hz | hz | hz
        · exact g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inr (.inl (by decide))) _ _ hz
        · exact g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inr (.inl (by decide))) _ _ hz
        · exact g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inl (by decide)) _ _ hz
      · exfalso
        rcases hz with hz | hz
        · exact g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inl (by decide)) _ _ hz
        · exact g4_tag_ne (a := "HSS") (b := "SEAF") (c := "K_seaf") (.inl (by decide)) _ _ hz
      · exact absurd (tuple_head hy) (pub_ne (by decide))
      · obtain rfl := g4_tag_val hz
        obtain ⟨j2, hj2⟩ := hsrcH
        rcases h2.2.2.2 with ⟨hsc, -⟩ | hh
        · exact .inr ⟨σ.idSN, hsc, by simp [honestIn, hss_receive_ac_send_aca]⟩
        obtain ⟨R, K, ⟨j, hj⟩, hs⟩ := hh.2.2 _ _ _ rfl
        rcases hs with hsc | ⟨k, sn, Sqn', j1, eK, eH, hj1⟩
        · exact .inr ⟨σ.idHN, hsc, by simp [honestIn, hss_receive_ac_send_aca]⟩
        rw [hx, hSHA, hSHA] at eH
        have e1 := (node_inj eH).2
        simp only [List.cons.injEq, and_true] at e1
        obtain ⟨rfl, rfl, rfl⟩ := g4_resStar_inj e1
        subst eK
        exact .inl ⟨σ.k, σ.RAND, σ.idSN, σ.Sqn, Sqn', j, j1, j2, rfl, hj, hj1, hj2⟩
    · exact g4_commit_nest (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact g4_commit_nest (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    -- Commit(idHN, supi, <'HSS','UE','K_seaf', …>): the UE's `K_seaf`, with the counter of the MAC it checked
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun y' hy => ?_, fun x hx => ?_,
        fun x hx => absurd hx (g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inr (.inl (by decide))) _ _),
        fun x hx _ => absurd hx (g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inl (by decide)) _ _)⟩
      · exfalso
        rcases hx with hx | hx | hx
        · exact g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inr (.inr (by decide))) _ _ hx
        · exact g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inr (.inr (by decide))) _ _ hx
        · exact g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inl (by decide)) _ _ hx
      · exfalso
        rcases hx with hx | hx
        · exact g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inl (by decide)) _ _ hx
        · exact g4_tag_ne (a := "HSS") (b := "UE") (c := "K_seaf") (.inl (by decide)) _ _ hx
      · exact absurd (tuple_head hy) (pub_ne (by decide))
      · obtain rfl := g4_tag_val hx
        obtain ⟨j2, hj2⟩ := hsrcH
        rcases agree with ⟨j, -, -, -, S, hjK, ⟨j1, hj1⟩ | ⟨j1, hj1⟩⟩ | ⟨j, hj⟩
        · exact .inl ⟨σ.k, σ.RAND, σ.idSN, σ.Sqn, S, j, j1, j2, rfl, hjK, hj1, hj2⟩
        · exact .inr ⟨σ.supi, σ.k, j1, hj1, by simp [honestIn, hss_receive_ac_send_aca]⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, hss_receive_ac_send_aca]⟩
    -- Commit(idHN, supi, <'HSS','UE','snname', idSN>)
    · refine g4_commit_hss_ue_nest (by decide) ?_
      rcases agree with ⟨j, hj1, -, -⟩ | ⟨j, hj⟩
      · exact .inl ⟨j, hj1⟩
      · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, hss_receive_ac_send_aca]⟩
    -- Commit(idHN, supi, <'HSS','UE','supi', supi>)
    · refine g4_commit_hss_ue_nest (by decide) ?_
      rcases agree with ⟨j, -, hj2, -⟩ | ⟨j, hj⟩
      · exact .inl ⟨j, hj2⟩
      · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, hss_receive_ac_send_aca]⟩
    -- Commit(idHN, supi, <'HSS','UE','RAND', RAND>)
    · exact g4_commit_nest (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    -- Honest
    · trivial
    · trivial
    · trivial
  · intro c hc
    simp only [hss_receive_ac_send_aca, List.mem_singleton] at hc
    subst hc
    have hsupi' := supiOk_later hle hsupi
    show chanOk σ.idHN σ.idSN ⟪pub "aca", pub "confirm", σ.supi⟫ tr'
    refine ⟨tuple_InvariantAC sig_knownAC rfl (by simp) ?_, fun tr'' hle' hsc => ?_,
      ⟨fun r s n e => ?_, fun R HX K AU e => ?_, fun x e => ?_⟩,
      .inr ⟨fun R HX K AU e => ?_, fun s e => ?_, fun r s n e => absurd (pub_inj (tuple_head e)) (by decide)⟩⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (pub_publishable _ _).1
      · exact (pub_publishable _ _).1
      · exact hsupi'.1
    · have hs'' := supiOk_later hle' hsupi'
      refine tuple_pub (by simp) ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact pub_publishable _ _
      · exact pub_publishable _ _
      · exact g4_pub_of_corrupt hs''.1 hs''.2.1 (.inr (.inl ⟨_, hsc⟩))
    · exact absurd (pub_inj (tuple_head e)) (by decide)
    · exact absurd (pub_inj (tuple_head e)) (by decide)
    · exact absurd (pub_inj (tuple_head (r := [σ.supi]) (r' := []) e)) (by decide)
    · exact absurd (pub_inj (tuple_head e)) (by decide)
    · have e' : (⟪pub "aca", pub "confirm", σ.supi⟫ : Bytes) = ⟪pub "aca", pub "confirm", s⟫ := e
      have e3 := tuple_inj_of_free pair_free (by simp) e'
      simp only [List.cons.injEq, and_true, true_and] at e3
      subst e3
      obtain ⟨j, hj⟩ := hrun
      refine ⟨⟨j, actionAt_later (erase_later hle) hj⟩, ⟨σ.k, σ.sqn_root, subRel_later (erase_later hle) hsub, hsupi'⟩,
        ueAgrS_later (erase_later hle) ?_⟩
      rcases agree with ⟨j', -, -, hj3, -⟩ | ⟨j', hj'⟩
      · exact .inl ⟨j', hj3⟩
      · exact .inr ⟨j', σ.k, hj'⟩⟩

/-! ## `hss_receive_air_send_aia` -/

theorem g4_union2 (a b : Bytes) : add(a, b) = mkUnionN "add" [a, b] := app_add [a, b]

theorem g4_view_pub (s : String) : (pub s).view? AppF = none := bytes_disjoint.app_lit _

/-- `'1' + y` is `'1'` or a union node. -/
theorem g4_mkUnion_shape (y : Bytes) : mkUnionN "add" [pub "1", y] = pub "1" ∨ ∃ zs, mkUnionN "add" [pub "1", y] = node "add" zs := by
  unfold mkUnionN
  have hlen := List.length_mergeSort (le := fun a b => compare a b != .gt) ([pub "1", y].flatMap (unionArgsN "add"))
  have hmem : ∀ z, z ∈ ([pub "1", y].flatMap (unionArgsN "add")).mergeSort (fun a b => compare a b != .gt) →
      z ∈ [pub "1", y].flatMap (unionArgsN "add") := fun z hz => (List.mem_mergeSort).1 hz
  generalize ([pub "1", y].flatMap (unionArgsN "add")).mergeSort (fun a b => compare a b != .gt) = L at hlen hmem
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, unionArgsN_of_none (g4_view_pub "1"),
    List.singleton_append, List.length_cons] at hlen hmem
  match L, hlen, hmem with
  | [z], hlen, hmem =>
    left
    have hz := hmem z (by simp)
    simp only [List.length_cons, List.length_nil] at hlen
    have hy : (unionArgsN "add") y = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hy] at hz
    simpa using hz
  | [], hlen, _ => simp at hlen
  | _ :: _ :: _, _, _ => exact .inr ⟨_, rfl⟩

theorem g4_xorArgs_u (y : Bytes) : xorArgs (mkUnionN "add" [pub "1", y]) = [mkUnionN "add" [pub "1", y]] := by
  rcases g4_mkUnion_shape y with h | ⟨zs, h⟩ <;> rw [h]
  · exact xorArgs_of_none (g4_view_pub _)
  · exact xorArgs_node (by decide) (by decide)

/-- **`SQN ⊕ AK` is not a pair**, for `SQN = '1' + y` and `AK = f5(k, R)`. -/
theorem g4_notPair_xor_union {k R y : Bytes} : notPair (mkXor [node "f5" [k, R], mkUnionN "add" [pub "1", y]]) := by
  intro p q e
  rw [hpair] at e
  have hU : mkUnionN "add" [pub "1", y] ≠ node "pair" [p, q] := by
    rcases g4_mkUnion_shape y with h | ⟨zs, h⟩ <;> rw [h]
    · intro h'; exact pair_ne_pub p q "1" (by rw [hpair]; exact h'.symm)
    · intro h'; exact absurd (node_inj h').1 (by decide)
  unfold mkXor at e
  have hmem : ∀ z, z ∈ xorCancel (([node "f5" [k, R], mkUnionN "add" [pub "1", y]].flatMap xorArgs).mergeSort
      (fun a b => compare a b != .gt)) → z = node "f5" [k, R] ∨ z = mkUnionN "add" [pub "1", y] := by
    intro z hz
    have := (List.mem_mergeSort).1 (mem_of_mem_xorCancel hz)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, xorArgs_node (f := "f5") (by decide) (by decide),
      g4_xorArgs_u, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at this
    exact this
  generalize xorCancel (([node "f5" [k, R], mkUnionN "add" [pub "1", y]].flatMap xorArgs).mergeSort
      (fun a b => compare a b != .gt)) = L at e hmem
  match L, e, hmem with
  | [], e, _ => exact absurd (node_inj e).1 (by decide)
  | [z], e, hmem =>
    rcases hmem z (by simp) with rfl | rfl
    · exact absurd (node_inj e).1 (by decide)
    · exact hU e
  | _ :: _ :: _, e, _ => exact absurd (node_inj e).1 (by decide)

theorem g4_notPair_comm {a b : Bytes} (h : notPair (mkXor [a, b])) : notPair (mkXor [b, a]) := by
  have : mkXor [b, a] = mkXor [a, b] := mkXor_eq_of_parity (fun x => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]; omega)
  rw [this]; exact h

/-- A public key derivation (`f5`, `SHA256`) of values with their invariants is publishable. -/
theorem g4_pubkdf {c : String} (hc : c = "f5" ∨ c = "SHA256") {a b : Bytes} {tr : ProofTrace}
    (ha : a.Invariant tr) (hb : b.Invariant tr) : (node c [a, b]).Publishable tr := by
  have hrole : AppRoles.role c = some .kdf := by rcases hc with rfl | rfl <;> rfl
  have hcr : c ∉ reserved := by rcases hc with rfl | rfl <;> decide
  refine g4_pub_of_corrupt (g4_kdf_inv hrole hcr ha hb) rfl ?_
  rw [node_label_kdf hrole hcr]
  change ((kdfLab c _).join _).IsCorrupt _
  rw [kdfLab_pub (by rcases hc with rfl | rfl <;> simp)]
  simp only [Label.isCorrupt_join]
  exact .inl (Label.isCorrupt_pub _)

/-- `runOk` holds for a flat printed tag that is not `<'SEAF','UE','RES_star', _>`. -/
theorem g4_run_flat {a b c : String} {y : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (h : a ≠ "SEAF" ∨ b ≠ "UE" ∨ c ≠ "RES_star") : runOk ⟪pub a, pub b, pub c, y⟫ acts tr :=
  fun _ hr => absurd hr (g4_tag_ne h _ _)

/-- `runOk` for a nested tag. -/
theorem g4_run_nest {a b c : String} {y : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (h : a ≠ "SEAF" ∨ b ≠ "UE" ∨ c ≠ "RES_star") : runOk ⟪pub a, pub b, ⟪pub c, y⟫⟫ acts tr :=
  g4_run_flat (y := y) h

private theorem nest5 (a b c d e : Bytes) :
    (⟪a,b,c,d,e⟫ : Bytes) = ⟪a,b,c,⟪d,e⟫⟫ := rfl

private theorem nest6 (a b c d e f : Bytes) :
    (⟪a,b,c,d,e,f⟫ : Bytes) = ⟪a,b,c,d,⟪e,f⟫⟫ := rfl

theorem hss_receive_air_send_aia_ok : RuleInvF hss_receive_air_send_aia pubL := ⟨by
  intro σ hs fr tr hwf htr hfr hpos _ hprems
  have p0 := hprems _ (List.getElem_mem (n := 1) (by simp [hss_receive_air_send_aia]))
  have p2 := hprems _ (List.getElem_mem (n := 2) (by simp [hss_receive_air_send_aia]))
  have p3 := hprems _ (List.getElem_mem (n := 3) (by simp [hss_receive_air_send_aia]))
  simp only [hss_receive_air_send_aia, List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact,
    stateInv_user] at p0 p2 p3
  have p0 : chanOk σ.idSN σ.idHN ⟪pub "air", ⟪⟪aenc(⟪σ.supi, σ.R⟫, pk(σ.sk_HN)), σ.idHN⟫, snid σ.idSN⟫⟫ tr := p0
  have p2 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := p2
  have p3 : σ.SqnHSS.Publishable tr ∧ σ.count.Publishable tr := p3
  obtain ⟨hsub, hk, hsupi, hsqn, hhn⟩ := p2
  have hx := p0.2.2.1.2.2 _ rfl
  have hsuci := tuple_args_publishableAC sig_knownAC rfl hx (by simp) _ (List.mem_cons_self ..)
  have hsnid := tuple_args_publishableAC sig_knownAC rfl hx (by simp) (snid σ.idSN) (by simp)
  have hsn := tuple_args_publishableAC sig_knownAC rfl hsnid (by simp) σ.idSN (by simp)
  have h0 := hfr 0 (by decide)
  have hRf := (hpos 0 (by decide)).1
  -- the values the step computes
  have hR : (hss_receive_air_send_aia.RAND fr).Publishable tr := pub_label h0.1 h0.2.1
  have hSqn : (add(pub "1", σ.SqnHSS)).Publishable tr := by
    rw [g4_union2]
    exact mkUnionN_publishable (by decide) (by decide) (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pub_publishable _ _
      · exact p3.1)
  have hk' := hk.1
  have hRi := hR.1
  have hAK : (f5(σ.k, hss_receive_air_send_aia.RAND fr)).Publishable tr := by
    rw [hf5]; exact g4_pubkdf (.inl rfl) hk' hRi
  have hs : (xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))).Publishable tr :=
    g4_xor_pub hSqn hAK
  have hnp : notPair (xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))) := by
    rw [xor2, hf5, g4_union2]; exact g4_notPair_comm g4_notPair_xor_union
  have hnp' : notPair (xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))) := by
    rw [xor2, hf5, g4_union2]; exact g4_notPair_comm g4_notPair_xor_union
  have hXI : (resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN).Invariant tr := by
    show (KDF(⟪f3(σ.k, hss_receive_air_send_aia.RAND fr), f4(σ.k, hss_receive_air_send_aia.RAND fr)⟫,
      ⟪snid σ.idSN, f2(σ.k, hss_receive_air_send_aia.RAND fr), hss_receive_air_send_aia.RAND fr⟫)).Invariant tr
    rw [hKDF, hf3, hf4, hf2]
    refine g4_kdf_inv role_KDF (by decide) (g4_pair_inv (g4_kdf_inv role_f3 (by decide) hk' hRi)
      (g4_kdf_inv role_f4 (by decide) hk' hRi)) ?_
    refine tuple_InvariantAC sig_knownAC rfl (by simp) ?_
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hsnid.1
    · exact g4_kdf_inv role_f2 (by decide) hk' hRi
    · exact hRi
  have hHX : (SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN,
      hss_receive_air_send_aia.RAND fr)).Publishable tr := by
    rw [hSHA]; exact g4_pubkdf (.inr rfl) hXI hRi
  have hKI := g4_kseaf_inv hk' hRi hsnid.1 hs.1
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [hss_receive_air_send_aia]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [hss_receive_air_send_aia, mask_union, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · trivial
    · exact g4_run_flat (by decide)
    · exact g4_run_flat (by decide)
    · exact g4_run_flat (by decide)
    · exact g4_run_flat (by decide)
    · exact g4_run_flat (by decide)
    · exact g4_run_flat (by decide)
    · rw [nest5]
      exact g4_run_flat (by decide)
    · trivial
    · trivial
    · trivial
  · have hrS : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", ⟪pub "supi", σ.supi⟫⟫)) := actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, printed_flat, mask_union])
    have hrK : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.idSN
        ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
          (xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)))⟫⟫)) :=
      actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, printed_flat, mask_union])
    have hrUE : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.supi
        ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
          (xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)))⟫⟫)) :=
      actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, printed_flat, mask_union])
    have hrU : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.supi
        ⟪pub "UE", pub "HSS", ⟪pub "supi", σ.supi⟫⟫)) := actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, printed_flat, mask_union])
    have hrN : ActionAt tr'.erase tr.length (LAction.user (Action.Running σ.idHN σ.supi
        ⟪pub "UE", pub "HSS", ⟪pub "snname", σ.idSN⟫⟫)) := actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, printed_flat, mask_union])
    have hA : hssAuth tr'.erase σ.k := by
      obtain ⟨p, e1, e2, -, hsa⟩ := hsub
      exact ⟨tr.length, σ.idHN, σ.supi, p, e1, e2, ⟨p + 3, actionAt_later (erase_later hle) hsa⟩, hrU⟩
    have hSrc : ActionAt tr'.erase tr.length (LAction.user (Action.Src (hss_receive_air_send_aia.RAND fr)
        ⟪xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)),
          f1(σ.k, ⟪add(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫)) :=
      actionAt_of_loggedAt hlog (by simp [hss_receive_air_send_aia, mask_union])
    have hMAC : (f1(σ.k, ⟪add(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)).Publishable tr' := by
      rw [hf1]
      refine mac_publishable role_f1 (by decide) (inv_later' hle hk')
        (g4_pair_inv (pub_later hle hSqn).1 (pub_later hle hR).1)
        (.inl ⟨fun s r e => ?_, fun e => absurd e (pair_ne_pub _ _ _)⟩)
      obtain ⟨rfl, rfl⟩ := g4_pair_inj e
      exact ⟨hA, tr.length, hSrc⟩
    have hAU : (⟪xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)),
        f1(σ.k, ⟪add(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫ : Bytes).Publishable tr' := by
      refine tuple_pub (by simp) ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pub_later hle hs
      · exact hMAC
    intro c hc
    simp only [hss_receive_air_send_aia, mask_union, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · show hssOk _ _ _ _ _ _ _ _ _ tr' ∧ _
      exact ⟨⟨ltkOk_later hle ⟨hsub, hk, hsupi, hsqn, hhn⟩, rfl, rfl, pub_later hle hR, hRf, pub_later hle hSqn,
        pub_later hle hsn, hnp', ⟨tr.length, hrS⟩, tr.length, hSrc⟩, pub_later hle hsuci⟩
    · show _ ∧ _
      refine ⟨pub_later hle hSqn, ?_⟩
      rw [g4_union2]
      exact mkUnionN_publishable (by decide) (by decide) (by decide) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact pub_publishable _ _
        · exact pub_later hle p3.2)
    · rw [nest6]
      show chanOk σ.idHN σ.idSN ⟪pub "aia", hss_receive_air_send_aia.RAND fr,
        SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr),
        kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
          (xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))),
        ⟪xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)),
          f1(σ.k, ⟪add(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫⟫ tr'
      refine ⟨tuple_InvariantAC sig_knownAC rfl (by simp) ?_, fun tr'' hle' hsc => ?_,
        ⟨fun r s n e => ?_, fun R HX K AU e => ?_, fun x e => ?_⟩,
        .inr ⟨fun R HX K AU e => ?_, fun s e => ?_, fun r s n e => absurd (pub_inj (tuple_head e)) (by decide)⟩⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact (pub_publishable _ _).1
        · exact (pub_later hle hR).1
        · exact (pub_later hle hHX).1
        · exact inv_later' hle hKI
        · exact hAU.1
      · have hK : (kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
            (xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)))).Publishable tr'' := by
          refine g4_pub_of_corrupt (inv_later' (Trace.le_trans _ _ _ hle hle') hKI) rfl ?_
          show ((node "KDF" [_, snid σ.idSN]).label tr'').IsCorrupt _
          rw [node_label_kdf role_KDF (by decide)]
          change ((kdfLab "KDF" _).join _).IsCorrupt _
          rw [kdfLab_KDF]
          simp only [Label.isCorrupt_join]
          obtain ⟨p, e1, e2, -, hsa⟩ := hsub
          exact .inl (.inr ⟨_, σ.idSN, rfl, hsc, σ.k, hss_receive_air_send_aia.RAND fr, _, rfl,
            tr.length, σ.idHN, σ.supi, p, e1, e2,
            ⟨p + 3, actionAt_later (erase_later (Trace.le_trans _ _ _ hle hle')) hsa⟩,
            actionAt_later (erase_later hle') hrN, actionAt_later (erase_later hle') hrUE⟩)
        refine tuple_pub (by simp) ?_
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact pub_publishable _ _
        · exact pub_later (Trace.le_trans _ _ _ hle hle') hR
        · exact pub_later (Trace.le_trans _ _ _ hle hle') hHX
        · exact hK
        · exact pub_later hle' hAU
      · exact absurd (pub_inj (tuple_head e)) (by decide)
      · have e' : (⟪pub "aia", hss_receive_air_send_aia.RAND fr,
            SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr),
            kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
              (xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))),
            ⟪xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)),
              f1(σ.k, ⟪add(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫⟫ : Bytes) =
            ⟪pub "aia", R, HX, K, AU⟫ := e
        obtain ⟨-, rfl, -, -, rfl⟩ := tuple5_inj e'
        exact ⟨pub_later hle hR, hAU⟩
      · exact absurd (pub_inj (tuple_head (r := []) e)) (by decide)
      · have e' : (⟪pub "aia", hss_receive_air_send_aia.RAND fr,
            SHA256(resStar σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN, hss_receive_air_send_aia.RAND fr),
            kseaf σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
              (xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr))),
            ⟪xor(add(pub "1", σ.SqnHSS), f5(σ.k, hss_receive_air_send_aia.RAND fr)),
              f1(σ.k, ⟪add(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr⟫)⟫⟫ : Bytes) =
            ⟪pub "aia", R, HX, K, AU⟫ := e
        obtain ⟨-, rfl, rfl, rfl, -⟩ := tuple5_inj e'
        exact ⟨⟨⟨tr.length, hrK⟩, σ.k, _, _, σ.supi, σ.sqn_root, rfl, subRel_later (erase_later hle) hsub,
          kOk_later hle hk, pub_later hle hsnid, pub_later hle hs, hnp, tr.length, hrN, hrUE⟩,
          σ.k, σ.idSN, add(pub "1", σ.SqnHSS), tr.length, rfl, rfl, hSrc⟩
      · exact absurd (pub_inj (tuple_head e)) (by decide)⟩

end «5G_aka».AE

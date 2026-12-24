import TamarinDyLean.ProtocolProofs.ACProofSetup
/-
  Design document §16: the rule obligations of the steps with the MAC of
  `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA_fix.spthy`, for the invariant of `AKABindFixInvSetup.lean`:
  the HSS sends it in `aia` (`hss_receive_air_send_aia`), the SEAF releases it with `Running_anonymous`
  (`seaf_receive_aia_send_authReq`), the UE checks it and commits
  (`ue_receive_authReq_freshness_success_send_authResp`).
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA_fix.ACAKABindFixRules1

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix».BF

/-! ## Multisets with exclusive or (as in `AKARulesG2.lean`) -/

theorem ugood_xorArgs {a : Bytes} (h : UGoodN "add" a) : ∀ y ∈ xorArgs a, UGoodN "add" y := by
  intro y hy
  unfold xorArgs at hy
  split at hy
  · next x hx =>
    have ha := eq_node_of_view' hx
    split at hy
    · rw [ha] at h; exact h.args y hy
    · split at hy
      · simp at hy
      · simp only [List.mem_singleton] at hy; subst hy; exact h
  · simp only [List.mem_singleton] at hy; subst hy; exact h

theorem ugood_mkXor {args : List Bytes} (h : ∀ a ∈ args, UGoodN "add" a) : UGoodN "add" (mkXor args) := by
  have hel : ∀ y ∈ (args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt), UGoodN "add" y := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).subset hy)
    exact ugood_xorArgs (h a ha) y hya
  unfold mkXor
  generalize hc : xorCancel ((args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt)) = c
  have hmem : ∀ y ∈ c, UGoodN "add" y := fun y hy => hel y (mem_of_mem_xorCancel (by rw [hc]; exact hy))
  rcases c with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · exact .app "zero" [] (by decide) (by simp)
  · exact hmem x (by simp)
  · exact .app "xor" _ (by decide) hmem

theorem hU : ∀ n, sig.hasSym "add" n = true → 2 ≤ n := by
  intro n h
  have hall : (sig.funs.all fun s => s.name != "add" || 2 ≤ s.arity) = true := by decide
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  have := List.all_eq_true.1 hall s hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact absurd hsn.1 h1
  · omega

/-- Normal values of this signature (multisets and exclusive or) are good for multisets. -/
theorem normal_ugood {b : Bytes} (h : IsNormal sig b) : UGoodN "add" b := by
  have hd := bytes_disjoint
  have hrhs : sig.rules.all (fun r => (rhsSimpleN "add") r.rhs) = true := by decide
  induction h with
  | pub b hb => exact .atom b (view_none_of_pub hd hb)
  | fresh b hb => exact .atom b (view_none_of_fresh hd hb)
  | app f args hs _ ih =>
    by_cases hu : f = "add"
    · subst hu
      rw [app_add]
      have h2 := hU _ hs
      have hflat : ∀ y ∈ args.flatMap (unionArgsN "add"), UGoodN "add" y ∧ (unionArgsN "add") y = [y] := by
        intro y hy
        obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 hy
        exact (ih a ha).unionArgs_elems y hya
      have hlen : 2 ≤ (args.flatMap (unionArgsN "add")).length := by
        refine Nat.le_trans h2 (length_flatMap_ge fun a ha => ?_)
        rcases (ih a ha).unionArgs_cases with he | ⟨hl, -⟩
        · rw [he]; simp
        · omega
      unfold mkUnionN
      split
      · next x hx =>
        have := congrArg List.length hx
        rw [List.length_mergeSort, List.length_singleton] at this
        omega
      · next xs hxs =>
        refine .union _ (by rw [List.length_mergeSort]; exact hlen) (fun a ha => ?_) (fun a ha => ?_)
        · exact (hflat a ((List.mergeSort_perm _ _).subset ha)).1
        · exact (hflat a ((List.mergeSort_perm _ _).subset ha)).2
    · unfold Tamarin.app
      by_cases hx : f = "xor"
      · subst hx
        simp only [sig_multiset, sig_dh, sig_xor, Bool.true_and, Bool.false_and, decide_true,
          Bool.false_eq_true, ↓reduceIte]
        exact ugood_mkXor ih
      · simp only [sig_multiset, sig_dh, sig_xor, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          hx, decide_false]
        cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
        | none => rw [acSym?_ne sig_ac hu]; exact .app f args hu ih
        | some b0 =>
          simp only
          obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
          have hsimple : (rhsSimpleN "add") r.rhs = true := List.all_eq_true.1 hrhs r hr
          unfold Semantics.RRule.rewrite? at hrw
          split at hrw
          · next g ps hlhs =>
            split at hrw
            · obtain ⟨sb, hm, rfl⟩ := Option.map_eq_some_iff.1 hrw
              have hgood := matchEquationTerms_goodN_aux ps (fun p _ => matchEquationTerm_goodN p) args ih hm (by simp)
              unfold rhsSimpleN at hsimple
              split at hsimple
              · next n hrhs' =>
                rw [hrhs']
                simp only [instEquationTerm]
                cases hl : sb.lookup n with
                | none => exact .app "⊥" [] (by decide) (by simp)
                | some v => exact hgood (n, v) (lookup_mem hl)
              · next g' hrhs' =>
                rw [hrhs']
                simp only [instEquationTerm, instEquationTerms]
                exact .app g' [] (by simpa using hsimple) (by simp)
              · cases hsimple
            · cases hrw
          · cases hrw

theorem unionArgs_ne_nil {b : Bytes} (h : UGoodN "add" b) : (unionArgsN "add") b ≠ [] := by
  rcases h.unionArgs_cases with he | ⟨hl, -⟩
  · rw [he]; simp
  · intro he; rw [he] at hl; simp at hl

/-- The multiset union of two normal values is a union node. -/
theorem union_node {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    ∃ L, add(a, b) = node "add" L := by
  have h1 := unionArgs_ne_nil (normal_ugood ha)
  have h2 := unionArgs_ne_nil (normal_ugood hb)
  have hl : 2 ≤ ([a, b].flatMap (unionArgsN "add")).length := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have e1 : 0 < ((unionArgsN "add") a).length := by cases hh : (unionArgsN "add") a <;> simp_all
    have e2 : 0 < ((unionArgsN "add") b).length := by cases hh : (unionArgsN "add") b <;> simp_all
    omega
  rw [union2]
  unfold mkUnionN
  split
  · next x hx =>
    have := congrArg List.length hx
    rw [List.length_mergeSort, List.length_singleton] at this
    omega
  · exact ⟨_, rfl⟩

/-- A sum of two distinct values that are their own only elements is a sum node of exactly both. -/
theorem mkXor2 {a b : Bytes} (xa : XAtom a) (xb : XAtom b) (hne : a ≠ b) :
    ∃ L, mkXor [a, b] = node "xor" L ∧ a ∈ L ∧ b ∈ L ∧ ∀ z ∈ L, z = a ∨ z = b := by
  have hflat : [a, b].flatMap xorArgs = [a, b] := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [xa, xb]; rfl
  unfold mkXor
  rw [hflat]
  have hp := List.mergeSort_perm [a, b] (fun a b => compare a b != .gt)
  generalize List.mergeSort [a, b] (fun a b => compare a b != .gt) = M at hp ⊢
  have hl := hp.length_eq
  match M, hl, hp with
  | [x, y], _, hp =>
    have hxy : x ≠ y := by
      intro e
      subst e
      have hnd : [x, x].Nodup := hp.nodup_iff.2 (by simp [hne])
      simp at hnd
    have hc : compare x y ≠ .eq := fun h => hxy (compare_eq_iff.1 h)
    have hcx : xorCancel [x, y] = [x, y] := by
      simp only [xorCancel, List.foldr, xorStep]
      simp [hc]
    rw [hcx]
    refine ⟨[x, y], rfl, hp.symm.subset (by simp), hp.symm.subset (by simp), fun z hz => ?_⟩
    have := hp.subset hz
    simpa using this

/-- `SQN ⊕ AK` for a union `SQN` of two normal values holds the union, a union node. -/
theorem xor_union {a b k R : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    (∃ L, add(a, b) = node "add" L) ∧ add(a, b) ∈ xorArgs (xor(f5(k, R), add(a, b))) := by
  obtain ⟨L, hL⟩ := union_node ha hb
  have x1 : XAtom (f5(k, R)) := by rw [hf5]; exact xorArgs_node (by decide) (by decide)
  have x2 : XAtom (add(a, b)) := by rw [hL]; exact xorArgs_node (by decide) (by decide)
  have hne : f5(k, R) ≠ add(a, b) := by
    rw [hf5, hL]; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨L', hL', -, hmem, -⟩ := mkXor2 x1 x2 hne
  refine ⟨⟨L, hL⟩, ?_⟩
  rw [xor2, hL', xorArgs_xor]
  exact hmem

/-! ## Subscriptions -/

/-- **A known subscriber key was revealed by its SUPI.** -/
theorem krev {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hk : kOk k tr) (hc : (k.label tr).IsCorrupt tr.erase) :
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) := by
  rw [hk.2.1] at hc
  obtain ⟨j, X, hj⟩ := hc
  obtain ⟨ri, hri, -, hrev⟩ := act_inv htr hj
  obtain ⟨supi', idHN', sqn', ⟨p', hs', hk', -, -⟩, hm1⟩ := hrev k rfl
  obtain ⟨p, hs, hk0, -, -⟩ := hsub
  have hpp : p' = p := by have := freshAt_inj (hk'.symm.trans hk0); omega
  subst hpp
  rw [← hs] at hs'
  subst hs'
  exact ⟨j, ri, hri, hm1⟩

/-! ## The HSS sends the MAC -/

theorem hss_receive_air_send_aia_ok : RuleInvF hss_receive_air_send_aia pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid σ.idSN σ.idHN
    ⟪pub "air", ⟪aenc(⟪σ.supi, σ.R⟫, pk(σ.sk_HN)), σ.idHN⟫, pub "5G", σ.idSN⟫))) (by simp [hss_receive_air_send_aia])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [hss_receive_air_send_aia])
  have h4 := hprems (Prem.linear (LFact.user (Fact.Sqn_HSS σ.supi σ.idHN σ.SqnHSS σ.sqn_root σ.count)))
    (by simp [hss_receive_air_send_aia])
  have h5 := hprems (Prem.linear (LFact.In σ.count)) (by simp [hss_receive_air_send_aia])
  simp only [Prem.fact, stateInv_user] at h2 h3 h4
  simp only [Prem.fact, stateInv_In] at h5
  have h2 : chanOk σ.cid σ.idHN ⟪pub "air", ⟪aenc(⟪σ.supi, σ.R⟫, pk(σ.sk_HN)), σ.idHN⟫, pub "5G", σ.idSN⟫ tr := h2
  have h3 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h3
  have h4 : σ.SqnHSS.Publishable tr ∧ σ.count.Publishable tr := h4
  have hm := chan_pub h2 (fun x e => pub_ne (by decide) (pair_inj e).1)
  have hsn : σ.idSN.Publishable tr := by
    have hm2 : (⟪⟪aenc(⟪σ.supi, σ.R⟫, pk(σ.sk_HN)), σ.idHN⟫, ⟪pub "5G", σ.idSN⟫⟫ : Bytes).Publishable tr :=
      (pair_args_pub hm).2
    exact (pair_args_pub (pair_args_pub hm2).2).2
  refine ⟨by simp [eventInv_mkInstance, hss_receive_air_send_aia, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [hss_receive_air_send_aia]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hR : (hss_receive_air_send_aia.RAND fr).Publishable tr' := pub_label h0.1 h0.2.1
  have hk := inv_later' hle h3.2.1.1
  have hsn' := pub_later hle hsn
  have hsnid : (snid σ.idSN).Publishable tr' := pair_pub (pub_publishable _ _) hsn'
  have hS : (add(pub "1", σ.SqnHSS)).Publishable tr' := app2_pub (pub_publishable _ _) (pub_later hle h4.1)
  have hK : (kseafF σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN (add(pub "1", σ.SqnHSS))).Publishable tr' :=
    kseafF_pub hk hR.1 hsn' hS
  have hf : ∀ c, (c = "f2" ∨ c = "f3" ∨ c = "f4" ∨ c = "f5" ∨ c = "f1_star" ∨ c = "f5_star") →
      (node c [σ.k, hss_receive_air_send_aia.RAND fr]).Publishable tr' := fun c hc => kfun_pub hc hk hR.1
  have hHX : (SHA256(KDF(⟪f3(σ.k, hss_receive_air_send_aia.RAND fr), f4(σ.k, hss_receive_air_send_aia.RAND fr)⟫,
      ⟪snid σ.idSN, f2(σ.k, hss_receive_air_send_aia.RAND fr), hss_receive_air_send_aia.RAND fr⟫),
      hss_receive_air_send_aia.RAND fr)).Publishable tr' := by
    rw [hf2, hf3, hf4]
    exact app2_pub (app2_pub (pair_pub (hf _ (by decide)) (hf _ (by decide)))
      (triple_pub hsnid (hf _ (by decide)) hR)) hR
  have hX : (xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), add(pub "1", σ.SqnHSS))).Publishable tr' :=
    app2_pub (by rw [hf5]; exact hf _ (by decide)) hS
  -- the `aia` message, publishable once the MAC is released
  have hmsg : ∀ tr'', tr' ≤ tr'' → (relAt tr''.erase σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN
      (add(pub "1", σ.SqnHSS)) ∨ scRev tr''.erase σ.idSN) →
      (⟪pub "aia", ⟪hss_receive_air_send_aia.RAND fr,
        SHA256(KDF(⟪f3(σ.k, hss_receive_air_send_aia.RAND fr), f4(σ.k, hss_receive_air_send_aia.RAND fr)⟫,
          ⟪snid σ.idSN, f2(σ.k, hss_receive_air_send_aia.RAND fr), hss_receive_air_send_aia.RAND fr⟫),
          hss_receive_air_send_aia.RAND fr),
        kseafF σ.k (hss_receive_air_send_aia.RAND fr) σ.idSN (add(pub "1", σ.SqnHSS)),
        ⟪xor(f5(σ.k, hss_receive_air_send_aia.RAND fr), add(pub "1", σ.SqnHSS)),
         f1(σ.k, ⟪add(pub "1", σ.SqnHSS), hss_receive_air_send_aia.RAND fr, snid σ.idSN⟫)⟫⟫⟫ : Bytes).Publishable tr'' := by
    intro tr'' hle2 hrel
    exact pair_pub (pub_publishable _ _) (quad_pub (pub_later hle2 hR) (pub_later hle2 hHX) (pub_later hle2 hK)
      (pair_pub (pub_later hle2 hX) (mac_pub (inv_later' hle2 hk) (pub_later hle2 hS).1 (pub_later hle2 hR).1
        (pub_later hle2 hsn').1 hrel)))
  intro c hc
  simp only [hss_receive_air_send_aia, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨pub_later hle h3.2.2.1, pub_later hle h2.1⟩
  · exact ⟨hS, app2_pub (pub_publishable _ _) (pub_later hle h4.2)⟩
  · refine ⟨pub_later hle h2.1, ?_, fun tr'' hle2 hsc => hmsg tr'' hle2 (.inr hsc), .inr ⟨_, _, _, σ.k,
      add(pub "1", σ.SqnHSS), rfl, rfl, hR, hHX, hK, hk, hS, hsn'⟩⟩
    exact pair_inv (pub_publishable _ _).1 (quad_inv hR.1 hHX.1 hK.1 (pair_inv hX.1
      (f1_inv hk (triple_inv hS.1 hR.1 hsnid.1))))⟩

/-! ## The SEAF releases the MAC -/

theorem seaf_receive_aia_send_authReq_ok : RuleInvF seaf_receive_aia_send_authReq pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.cid)))
    (by simp [seaf_receive_aia_send_authReq])
  have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid σ.idHN σ.idSN
    ⟪pub "aia", σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫))) (by simp [seaf_receive_aia_send_authReq])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hsn, hcs, hid, hcid⟩ : σ.SNID.Publishable tr ∧ σ.conc_supi.Publishable tr ∧ σ.idHN.Publishable tr ∧
      σ.cid.Publishable tr := h1
  have h2 : chanOk σ.cid σ.idSN ⟪pub "aia", ⟪σ.RAND, σ.HXRES_star, σ.K_seaf, σ.AUTN⟫⟫ tr := h2
  -- `RAND` and `K_seaf` are publishable, and `AUTN` once the SEAF released its MAC
  have key : σ.RAND.Publishable tr ∧ σ.K_seaf.Publishable tr ∧ ∀ tr', tr ≤ tr' →
      ActionAt tr'.erase tr.length (LAction.user (Action.Running_anonymous σ.idSN
        ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", σ.K_seaf⟫⟫)) → σ.AUTN.Publishable tr' := by
    rcases h2.2.2.2 with hm | ⟨R, HX, K, k, s, e, eK, hR, -, hK, hk, hs, hB⟩
    · obtain ⟨hR, -, hK, hA⟩ := quad_args_pub (pair_args_pub hm).2
      exact ⟨hR, hK, fun tr' hle _ => pub_later hle hA⟩
    · obtain ⟨e1, -, e3, e4⟩ := tuple4_inj (pair_inj e).2
      rw [e1, e3, e4]
      refine ⟨hR, hK, fun tr' hle hact => ?_⟩
      have hk' := inv_later' hle hk
      have hR' := pub_later hle hR
      have hs' := pub_later hle hs
      refine pair_pub (app2_pub (by rw [hf5]; exact kfun_pub (by decide) hk' hR'.1) hs') ?_
      refine mac_pub hk' hs'.1 hR'.1 (pub_later hle hB).1 (.inl ⟨tr.length, ?_⟩)
      rw [← eK]
      exact hact
  obtain ⟨hR, hK, hA⟩ := key
  refine ⟨by simp [eventInv_mkInstance, seaf_receive_aia_send_authReq, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at hc
    subst hc
    exact ⟨pub_later hle hsn, pub_later hle hcs, pub_later hle hid, pub_later hle hR, pub_later hle hK,
      pub_later hle hcid⟩
  · intro o ho
    simp only [seaf_receive_aia_send_authReq, List.mem_singleton] at ho
    subst ho
    exact triple_pub (pub_later hle hR)
      (hA tr' hle (actionAt_of_loggedAt hlog (by simp [seaf_receive_aia_send_authReq]; rfl))) (pub_later hle hsn)⟩

/-! ## The UE checks the MAC -/

theorem ue_receive_authReq_freshness_success_send_authResp_ok :
    RuleInvF ue_receive_authReq_freshness_success_send_authResp pubL := RuleInv.toF ⟨by
  intro σ hs fr tr hwf htr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.SqnUE σ.sqn_root σ.count)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.RAND, ⟪xor(f5(σ.k, σ.RAND), add(σ.SqnUE, σ.dif)),
    f1(σ.k, ⟪add(σ.SqnUE, σ.dif), σ.RAND, pub "5G", σ.idSN⟫)⟫, pub "5G", σ.idSN⟫))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  have h3 : (⟪σ.RAND, ⟪xor(f5(σ.k, σ.RAND), add(σ.SqnUE, σ.dif)),
    f1(σ.k, ⟪add(σ.SqnUE, σ.dif), σ.RAND, snid σ.idSN⟫)⟫, snid σ.idSN⟫ : Bytes).Publishable tr := h3
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.SqnUE.Publishable tr ∧ σ.count.Publishable tr := h2
  obtain ⟨-, -, -, -, -, hnSqn, -, -, hndif, -⟩ := hwf
  obtain ⟨hRAND, hAM, hsnid⟩ := triple_args_pub h3
  obtain ⟨hX, hM⟩ := pair_args_pub hAM
  have hidSN := (pair_args_pub hsnid).2
  obtain ⟨hL, hU⟩ := xor_union (k := σ.k) (R := σ.RAND) hnSqn hndif
  have hUp := xorArgs_publishable hX _ hU
  have hdif : σ.dif.Publishable tr := (union_args_pub hUp).2
  -- the MAC: released by the SEAF of `idSN`, `idSN`'s channels compromised, or `k` revealed
  have hcase : relAt tr.erase σ.k σ.RAND σ.idSN (add(σ.SqnUE, σ.dif)) ∨ scRev tr.erase σ.idSN ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev σ.supi ⟪pub "k", σ.k⟫)) := by
    rcases mac_corrupt (corrupt_of_canFlow hM.2) with ⟨k', s, r, sn, e, hrel⟩ | hkc
    · simp only [List.cons.injEq, and_true] at e
      obtain ⟨rfl, e2⟩ := e
      obtain ⟨rfl, rfl, e3⟩ := triple_inj e2
      obtain ⟨-, rfl⟩ := pair_inj e3
      exact hrel.imp id .inl
    · exact .inr (.inr (krev htr h1.1 h1.2.1 hkc))
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    all_goals first | trivial | exact commitOk_ne2 (by decide) | exact commitOk_ne3 (by decide) | skip
    -- `Commit(supi, idSN, <'UE','SEAF',<'K_seaf', K_seaf>>)`
    intro x hx
    obtain rfl := (pair_inj (triple_inj hx).2.2).2
    refine ⟨?_, σ.supi, σ.idHN, σ.sqn_root, σ.k, σ.RAND, add(σ.SqnUE, σ.dif), h1.1,
      by simp [ue_receive_authReq_freshness_success_send_authResp], rfl, hL⟩
    rcases hcase with hrel | hsc | ⟨j, hj⟩
    · exact .inl hrel
    · exact .inr (.inr ⟨σ.idSN, hsc, by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp]⟩)
    · exact .inr (.inl ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp]⟩)
  · have hk := inv_later' hle h1.2.1.1
    have hR := pub_later hle hRAND
    intro c hc
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl
    · exact kseafF_pub hk hR.1 (pub_later hle hidSN) (pub_later hle hUp)
    · exact ⟨pub_later hle hUp, app2_pub (pub_later hle h2.2) (pub_later hle hdif)⟩
  · intro o ho
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_singleton] at ho
    subst ho
    have hk := inv_later' hle h1.2.1.1
    have hR := pub_later hle hRAND
    show (KDF(⟪f3(σ.k, σ.RAND), f4(σ.k, σ.RAND)⟫, ⟪snid σ.idSN, f2(σ.k, σ.RAND), σ.RAND⟫)).Publishable tr'
    rw [hf2, hf3, hf4]
    exact app2_pub (pair_pub (kfun_pub (by decide) hk hR.1) (kfun_pub (by decide) hk hR.1))
      (triple_pub (pub_later hle hsnid) (kfun_pub (by decide) hk hR.1) hR)⟩

end «5G_aka_fix».BF

/- UE rules. Normalize the mask order with mask_union before applying the MAC invariant.
Adapted from Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/_5G_AKA/AKARulesG2.lean for the printed rules. -/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAExportInvSetup

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».AE

/-! ## Tuples -/

theorem g2_node_eq {f g : String} {a b : List Bytes} : node f a = node g b ↔ f = g ∧ a = b :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem g2_tup1 (x : Bytes) : tuple sig [x] = x := rfl

theorem g2_flat4 (a b c d : Bytes) : (⟪a, b, ⟪c, d⟫⟫ : Bytes) = ⟪a, b, c, d⟫ := rfl

set_option hygiene false in
/-- Refute an equation of tuples with different public tags. -/
macro "g2_refute" h:ident : tactic => `(tactic|
  ((simp only [tuple_cons_of_free pair_free, g2_tup1, g2_node_eq, List.cons.injEq, pub_eq_pub] at $h:ident) <;>
    (try simp at $h:ident)))

/-! ## Multisets with exclusive or (as in `AKASourcesProofs.lean`) -/

theorem g2_union2 (a b : Bytes) : add(a, b) = mkUnionN "add" [a, b] := app_add [a, b]

theorem g2_ugood_xorArgs {a : Bytes} (h : UGoodN "add" a) : ∀ y ∈ xorArgs a, UGoodN "add" y := by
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

theorem g2_ugood_mkXor {args : List Bytes} (h : ∀ a ∈ args, UGoodN "add" a) : UGoodN "add" (mkXor args) := by
  have hel : ∀ y ∈ (args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt), UGoodN "add" y := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).subset hy)
    exact g2_ugood_xorArgs (h a ha) y hya
  unfold mkXor
  generalize hc : xorCancel ((args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt)) = c
  have hmem : ∀ y ∈ c, UGoodN "add" y := fun y hy => hel y (mem_of_mem_xorCancel (by rw [hc]; exact hy))
  rcases c with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · exact .app "zero" [] (by decide) (by simp)
  · exact hmem x (by simp)
  · exact .app "xor" _ (by decide) hmem

theorem g2_hU : ∀ n, sig.hasSym "add" n = true → 2 ≤ n := by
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
theorem g2_normal_ugood {b : Bytes} (h : IsNormal sig b) : UGoodN "add" b := by
  have hd := bytes_disjoint
  have hrhs : sig.rules.all (fun r => rhsSimpleN "add" r.rhs) = true := by decide
  induction h with
  | pub b hb => exact .atom b (view_none_of_pub hd hb)
  | fresh b hb => exact .atom b (view_none_of_fresh hd hb)
  | app f args hs _ ih =>
    by_cases hu : f = "add"
    · subst hu
      rw [app_add]
      have h2 := g2_hU _ hs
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
        exact g2_ugood_mkXor ih
      · simp only [sig_multiset, sig_dh, sig_xor, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          hx, decide_false]
        cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
        | none => rw [acSym?_ne sig_ac hu]; exact .app f args hu ih
        | some b0 =>
          simp only
          obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
          have hsimple : rhsSimpleN "add" r.rhs = true := List.all_eq_true.1 hrhs r hr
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

theorem g2_unionArgs_ne_nil {b : Bytes} (h : UGoodN "add" b) : (unionArgsN "add") b ≠ [] := by
  rcases h.unionArgs_cases with he | ⟨hl, -⟩
  · rw [he]; simp
  · intro he; rw [he] at hl; simp at hl

/-- The multiset union of two normal values is a union node. -/
theorem g2_union_node {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    ∃ L, add(a, b) = node "add" L := by
  have h1 := g2_unionArgs_ne_nil (g2_normal_ugood ha)
  have h2 := g2_unionArgs_ne_nil (g2_normal_ugood hb)
  have hl : 2 ≤ ([a, b].flatMap (unionArgsN "add")).length := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have e1 : 0 < ((unionArgsN "add") a).length := by cases hh : (unionArgsN "add") a <;> simp_all
    have e2 : 0 < ((unionArgsN "add") b).length := by cases hh : (unionArgsN "add") b <;> simp_all
    omega
  rw [g2_union2]
  unfold mkUnionN
  split
  · next x hx =>
    have := congrArg List.length hx
    rw [List.length_mergeSort, List.length_singleton] at this
    omega
  · exact ⟨_, rfl⟩

/-! ## Sums of two elements -/

/-- A sum of two distinct values that are their own only elements is a sum node with both. -/
theorem g2_mkXor2 {a b : Bytes} (xa : XAtom a) (xb : XAtom b) (hne : a ≠ b) :
    ∃ L, mkXor [a, b] = node "xor" L ∧ a ∈ L ∧ b ∈ L := by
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
    exact ⟨[x, y], rfl, hp.symm.subset (by simp), hp.symm.subset (by simp)⟩

/-- `SQN ⊕ AK` for a union `SQN` of two normal values is a sum node, not a pair, and holds the union. -/
theorem g2_xor_union {a b k R : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    notPair (xor(f5(k, R), add(a, b))) ∧ add(a, b) ∈ xorArgs (xor(f5(k, R), add(a, b))) := by
  obtain ⟨L, hL⟩ := g2_union_node ha hb
  have x1 : XAtom (f5(k, R)) := by rw [hf5]; exact xorArgs_node (by decide) (by decide)
  have x2 : XAtom (add(a, b)) := by rw [hL]; exact xorArgs_node (by decide) (by decide)
  have hne : f5(k, R) ≠ add(a, b) := by
    rw [hf5, hL]; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨L', hL', -, hmem⟩ := g2_mkXor2 x1 x2 hne
  rw [xor2, hL']
  refine ⟨fun c d h => ?_, by rw [xorArgs_xor]; exact hmem⟩
  rw [hpair] at h
  exact absurd (node_inj h).1 (by decide)

/-- `g2_xor_union` with the sum written `SQN ⊕ AK`. -/
theorem g2_xor_union' {a b k R : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    notPair (xor(add(a, b), f5(k, R))) ∧ add(a, b) ∈ xorArgs (xor(add(a, b), f5(k, R))) := by
  obtain ⟨L, hL⟩ := g2_union_node ha hb
  have x1 : XAtom (f5(k, R)) := by rw [hf5]; exact xorArgs_node (by decide) (by decide)
  have x2 : XAtom (add(a, b)) := by rw [hL]; exact xorArgs_node (by decide) (by decide)
  have hne : add(a, b) ≠ f5(k, R) := by
    rw [hf5, hL]; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨L', hL', hmem, -⟩ := g2_mkXor2 x2 x1 hne
  rw [xor2, hL']
  refine ⟨fun c d h => ?_, by rw [xorArgs_xor]; exact hmem⟩
  rw [hpair] at h
  exact absurd (node_inj h).1 (by decide)

/-! ## Subscriptions -/

/-- `j < length`, for an action of the trace. -/
theorem g2_actionAt_lt {tr : ProofTrace} {j : Nat} {a : LAction Action} (h : ActionAt tr.erase j a) :
    j < tr.length := by
  obtain ⟨ri, hri, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
  rw [Trace.length_erase] at this; omega

/-- **A SUPI subscribes to one home network**: the event of `Subscribe(supi, _)` is at the position after
    its fresh values, and has one `Subscribe`. -/
theorem g2_sub_unique {tr : ProofTrace} (htr : tr.Invariant) {supi idHN idHN' k sqn : Bytes}
    (h1 : subRel supi idHN k sqn tr.erase) (h2 : subAt tr.erase supi idHN') : idHN' = idHN := by
  obtain ⟨p, hs, -, -, ⟨ri, hri, hmem⟩⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hjl := g2_actionAt_lt hj
  obtain ⟨ri', hri', -, ⟨p', hs', hlen⟩, sqn', hacts⟩ := act_inv htr hj
  rw [Trace.length_prefix, Nat.min_eq_right (by omega)] at hlen
  have hpp : p' = p := freshAt_inj (hs'.symm.trans hs)
  subst hpp
  have hjp : j = p' + 3 := hlen
  subst hjp
  obtain rfl := eventLoggedAt_unique hri hri'
  rw [hacts] at hmem
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, true_and, List.not_mem_nil, or_false,
    reduceCtorEq] at hmem
  exact hmem.symm

/-- **A known subscriber key was revealed by its SUPI.** -/
theorem g2_krev {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hk : kOk k tr) (hp : k.Publishable tr) :
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) := by
  have hc := corrupt_of_canFlow hp.2
  rw [hk.2.1] at hc
  obtain ⟨j, X, hj⟩ := hc
  obtain ⟨ri, hri, -, hrev⟩ := act_inv htr hj
  obtain ⟨supi', idHN', sqn', ⟨p', hs', hk', -, -⟩, hm1, -⟩ := hrev.1 k rfl
  obtain ⟨p, hs, hk0, -, -⟩ := hsub
  have hpp : p' = p := by have := freshAt_inj (hk'.symm.trans hk0); omega
  subst hpp
  rw [← hs] at hs'
  subst hs'
  exact ⟨j, ri, hri, hm1⟩

/-- **The HSS that authenticated the key `k` of `supi`** (`f1`'s predicate) is `supi`'s home network. -/
theorem g2_hss {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (ha : hssAuth tr.erase k) :
    ∃ j, ActionAt tr.erase j
      (LAction.user (Action.Running idHN supi ⟪pub "UE", pub "HSS", ⟪pub "supi", supi⟫⟫)) := by
  obtain ⟨j, idHN', supi', p', hs', hk', hsa, hR⟩ := ha
  have hsub' := hsub
  obtain ⟨p, hs, hk0, -, -⟩ := hsub'
  have hpp : p' = p := by have := freshAt_inj (hk'.symm.trans hk0); omega
  subst hpp
  rw [← hs] at hs'
  subst hs'
  have := g2_sub_unique htr hsub hsa
  subst this
  exact ⟨j, hR⟩

/-- **The HSS that ran with the subscriber of the key `k` on `sn`** (the label of `K_seaf`, `f1`'s predicate for
    `'SEAF'`) is `supi`'s home network. -/
theorem g2_hssSn {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn sn K : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (ha : hssSn k sn K tr.erase) :
    ∃ j, ActionAt tr.erase j
      (LAction.user (Action.Running idHN supi ⟪pub "UE", pub "HSS", ⟪pub "snname", sn⟫⟫)) ∧
      ActionAt tr.erase j (.user (Action.Running idHN supi ⟪pub "UE", pub "HSS", pub "K_seaf", K⟫)) := by
  obtain ⟨j, idHN', supi', p', hs', hk', hsa, hR⟩ := ha
  have hsub' := hsub
  obtain ⟨p, hs, hk0, -, -⟩ := hsub'
  have hpp : p' = p := by have := freshAt_inj (hk'.symm.trans hk0); omega
  subst hpp
  rw [← hs] at hs'
  subst hs'
  have := g2_sub_unique htr hsub hsa
  subst this
  exact ⟨j, hR⟩

/-- **A subscriber key with a corrupt label was revealed by its SUPI.** -/
theorem g2_krevC {tr : ProofTrace} (htr : tr.Invariant) {supi idHN k sqn : Bytes}
    (hsub : subRel supi idHN k sqn tr.erase) (hk : kOk k tr) (hc : (k.label tr).IsCorrupt tr.erase) :
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev supi ⟪pub "k", k⟫)) := by
  rw [hk.2.1] at hc
  obtain ⟨j, X, hj⟩ := hc
  obtain ⟨ri, hri, -, hrev⟩ := act_inv htr hj
  obtain ⟨supi', idHN', sqn', ⟨p', hs', hk', -, -⟩, hm1, -⟩ := hrev.1 k rfl
  obtain ⟨p, hs, hk0, -, -⟩ := hsub
  have hpp : p' = p := by have := freshAt_inj (hk'.symm.trans hk0); omega
  subst hpp
  rw [← hs] at hs'
  subst hs'
  exact ⟨j, ri, hri, hm1⟩

/-- A UE's published `RES_star` is not a `K_seaf`, nor its inner derivation (`s` is not a pair). -/
theorem g2_noResPub {tr : ProofTrace} (htr : tr.Invariant) {k R sn s : Bytes} (hnp : notPair s) :
    ¬ resPub tr.erase (kseaf k R sn s) ∧ ¬ resPub tr.erase (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫)) := by
  have shape : ∀ r, resPub tr.erase r → ∃ k R sn, r = resStar k R sn := by
    rintro r ⟨j, a, b, hj⟩
    obtain ⟨ri, hri, -, hrun⟩ := act_inv htr hj
    obtain ⟨k, R, sn, -, -, -, e, -⟩ := hrun r rfl
    exact ⟨k, R, sn, e⟩
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨k', R', sn', e⟩ := shape _ hp
    have e' : node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn] =
        node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
      rw [← hKDF, ← hKDF]; exact e
    have := (node_inj e').2
    simp only [List.cons.injEq, and_true] at this
    have h1 := this.1
    rw [hKDF, hpair] at h1
    exact absurd (node_inj h1).1 (by decide)
  · obtain ⟨k', R', sn', e⟩ := shape _ hp
    have e' : node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫] =
        node "KDF" [⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', f2(k', R'), R'⟫] := by
      rw [← hKDF, ← hKDF]; exact e
    have := (node_inj e').2
    simp only [List.cons.injEq, and_true] at this
    have h2 := this.2
    rw [tuple_cons_of_free pair_free, tuple_cons_of_free pair_free] at h2
    have h3 := (node_inj h2).2
    simp only [List.cons.injEq, and_true] at h3
    exact hnp _ _ (by simpa [tuple] using h3.2)

/-! ## Publishable values -/

/-- A public key derivation (`f5`, `f1_star`, `f5_star`, `SHA256`) of values with the invariant. -/
theorem g2_pubkdf {c : String} (hc : c = "f5" ∨ c = "f1_star" ∨ c = "f5_star" ∨ c = "SHA256")
    {args : List Bytes} {tr : ProofTrace} (h : ∀ a ∈ args, a.Invariant tr) : (node c args).Publishable tr := by
  have hrole : AppRoles.role c = some .kdf := by rcases hc with rfl | rfl | rfl | rfl <;> rfl
  have hcr : c ∉ reserved := by rcases hc with rfl | rfl | rfl | rfl <;> decide
  refine ⟨(node_Invariant_kdf hrole hcr args tr).2 h, ?_⟩
  intro trL _ _
  rw [node_label_kdf hrole hcr]
  simp only [Label.isCorrupt_join]
  left
  change (kdfLab c args).IsCorrupt trL
  rw [kdfLab_pub hc]
  exact Label.isCorrupt_pub trL

/-- A key derivation of values with the invariant has the invariant. -/
theorem g2_kdf_inv {c : String} (hc : c = "f2" ∨ c = "f3" ∨ c = "f4" ∨ c = "KDF") {args : List Bytes}
    {tr : ProofTrace} (h : ∀ a ∈ args, a.Invariant tr) : (node c args).Invariant tr := by
  have hrole : AppRoles.role c = some .kdf := by rcases hc with rfl | rfl | rfl | rfl <;> rfl
  have hcr : c ∉ reserved := by rcases hc with rfl | rfl | rfl | rfl <;> decide
  exact (node_Invariant_kdf hrole hcr args tr).2 h

theorem g2_pair_inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (⟪a, b⟫ : Bytes).Invariant tr :=
  tuple_InvariantAC sig_knownAC rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem g2_triple_inv {a b c : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr)
    (hc : c.Invariant tr) : (⟪a, b, c⟫ : Bytes).Invariant tr :=
  tuple_InvariantAC sig_knownAC rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> assumption)

/-- `<CK, IK>` of values with the invariant. -/
theorem g2_ckik_inv {k R : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr) :
    (⟪f3(k, R), f4(k, R)⟫ : Bytes).Invariant tr := by
  have h2 : ∀ a ∈ [k, R], a.Invariant tr := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption
  exact g2_pair_inv (by rw [hf3]; exact g2_kdf_inv (.inr (.inl rfl)) h2)
    (by rw [hf4]; exact g2_kdf_inv (.inr (.inr (.inl rfl))) h2)

theorem g2_snid_inv {sn : Bytes} {tr : ProofTrace} (h : sn.Invariant tr) : (snid sn).Invariant tr :=
  g2_pair_inv (pub_publishable "5G" tr).1 h

/-- `RES_star` of values with the invariant has the invariant. -/
theorem g2_resStar_inv {k R sn : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : sn.Invariant tr) : (resStar k R sn).Invariant tr := by
  show (KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, f2(k, R), R⟫)).Invariant tr
  rw [hKDF]
  refine g2_kdf_inv (.inr (.inr (.inr rfl))) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl)
  · exact g2_ckik_inv hk hR
  · refine g2_triple_inv (g2_snid_inv hsn) ?_ hR
    rw [hf2]
    exact g2_kdf_inv (.inl rfl) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

/-- `K_seaf` of values with the invariant has the invariant. -/
theorem g2_kseaf_inv {k R sn s : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : sn.Invariant tr) (hs : s.Invariant tr) : (kseaf k R sn s).Invariant tr := by
  show (KDF(KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn)).Invariant tr
  rw [hKDF, hKDF]
  refine g2_kdf_inv (.inr (.inr (.inr rfl))) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl)
  · refine g2_kdf_inv (.inr (.inr (.inr rfl))) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact g2_ckik_inv hk hR
    · exact g2_pair_inv (g2_snid_inv hsn) hs
  · exact g2_snid_inv hsn

/-- A `RES_star` that a UE published is publishable. -/
theorem g2_resStar_pub {k R sn : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hR : R.Invariant tr)
    (hsn : sn.Invariant tr) (hp : resPub tr.erase (resStar k R sn)) : (resStar k R sn).Publishable tr := by
  refine ⟨g2_resStar_inv hk hR hsn, ?_⟩
  intro trL hle _
  have e : resStar k R sn = node "KDF" [⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, f2(k, R), R⟫] := hKDF _ _
  rw [e, node_label_kdf role_KDF (by decide)]
  simp only [Label.isCorrupt_join]
  left
  change (kdfLab "KDF" _).IsCorrupt trL
  rw [kdfLab_KDF]
  left
  rw [← e]
  exact resPub_later hle hp

/-! ## The obligations -/

theorem ue_send_attachReq_ok : RuleInvF ue_send_attachReq pubL := ⟨by
  intro σ hs fr tr hwf htr hfr hpos _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_send_attachReq])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.idHN σ.pk_HN))) (by simp [ue_send_attachReq])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  obtain ⟨sk, hpk, hhn, hsk, hid⟩ : ∃ sk, σ.pk_HN = pk(sk) ∧ hnKey σ.idHN sk ∧ skOk sk tr ∧ σ.idHN.Publishable tr := h2
  refine ⟨by simp [eventInv_mkInstance, ue_send_attachReq, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_send_attachReq, List.mem_singleton] at hc
    subst hc
    exact ltkOk_later hle h1
  · intro o ho
    simp only [ue_send_attachReq, List.mem_singleton] at ho
    subst ho
    show (⟪aenc(⟪σ.supi, ue_send_attachReq.R fr⟫, σ.pk_HN), σ.idHN⟫ : Bytes).Publishable tr'
    have h1' := ltkOk_later hle h1
    have hsk' := skOk_later hle hsk
    have h0 := lift3 hle (hfr 0 (by decide))
    have hl0 : (fr[0]).label tr' = Label.pub := by simpa [pubL] using h0.2.1
    have hR : (ue_send_attachReq.R fr).Publishable tr' := pub_label h0.1 hl0
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, pub_later hle hid⟩
    have haenc : aenc(⟪σ.supi, ue_send_attachReq.R fr⟫, σ.pk_HN) =
        node "aenc" [⟪σ.supi, ue_send_attachReq.R fr⟫, node "pk" [sk]] := by
      rw [hpk]
      rw [TamarinDyLean.app_of_freeSym sig (by decide) _ (f := "pk"), TamarinDyLean.app_of_freeSym sig (by decide) _ (f := "aenc")]
    rw [haenc]
    refine aenc_publishable (g2_pair_inv h1'.2.2.1.1 hR.1) hsk'.1
      (Bytes.wellFormed_of_invariant _ _ hsk'.1) (.inl ⟨?_, trivial⟩)
    -- the SUPI is as secret as its home network's key (and the random value public)
    refine tuple_canFlowAC sig_knownAC rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, fun trL _ _ => ?_⟩
    · intro trL hle2 hc
      rw [hsk'.2.1] at hc
      rw [h1'.2.2.1.2.1]
      obtain ⟨p, -, -, -, hsub⟩ := h1'.1
      exact .inr (.inr ⟨σ.idHN, sk, ⟨p + 3, actionAt_later hle2 hsub⟩, hhn, hc⟩)
    · have := hR.2
      exact corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (by assumption) this)⟩


theorem ue_receive_authReq_fail_freshness_send_sync_failure_ok :
    RuleInvF ue_receive_authReq_fail_freshness_send_sync_failure pubL := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.SqnUE σ.sqn_root σ.count)))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.RAND, ⟪xor(σ.SqnHSS, f5(σ.k, σ.RAND)), f1(σ.k, ⟪σ.SqnHSS, σ.RAND⟫)⟫, pub "5G", σ.idSN⟫))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  have h3 : (⟪σ.RAND, ⟪xor(σ.SqnHSS, f5(σ.k, σ.RAND)), f1(σ.k, ⟪σ.SqnHSS, σ.RAND⟫)⟫, ⟪pub "5G", σ.idSN⟫⟫ :
    Bytes).Publishable tr := h3
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.SqnUE.Publishable tr ∧ σ.count.Publishable tr := h2
  have hR := tuple_args_publishableAC sig_knownAC rfl h3 (by simp) σ.RAND (by simp)
  refine ⟨by simp [eventInv_mkInstance, ue_receive_authReq_fail_freshness_send_sync_failure, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_receive_authReq_fail_freshness_send_sync_failure, List.mem_singleton] at hc
    subst hc
    exact ⟨pub_later hle h2.1, pub_later hle h2.2⟩
  · intro o ho
    simp only [ue_receive_authReq_fail_freshness_send_sync_failure, List.mem_singleton] at ho
    subst ho
    show (⟪xor(σ.SqnUE, f5_star(σ.k, σ.RAND)), f1_star(σ.k, ⟪σ.SqnUE, σ.RAND⟫)⟫ : Bytes).Publishable tr'
    have hk := inv_later' hle h1.2.1.1
    have hR' := pub_later hle hR
    have hS := pub_later hle h2.1
    have h2args : ∀ a ∈ [σ.k, σ.RAND], a.Invariant tr' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl)
      · exact hk
      · exact hR'.1
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_⟩
    · rw [xor2]
      refine mkXor_publishable ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact hS
      · rw [hf5s]; exact g2_pubkdf (.inr (.inr (.inl rfl))) h2args
    · rw [hf1s]
      refine g2_pubkdf (.inr (.inl rfl)) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact hk
      · exact g2_pair_inv hS.1 hR'.1⟩

theorem ue_receive_authReq_freshness_success_send_authResp_ok :
    RuleInvF ue_receive_authReq_freshness_success_send_authResp pubL := RuleInv.toF ⟨by
  intro σ hs fr tr hwf htr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.SqnUE σ.sqn_root σ.count)))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.RAND, ⟪xor(f5(σ.k, σ.RAND), add(σ.SqnUE, σ.dif)),
    f1(σ.k, ⟪add(σ.SqnUE, σ.dif), σ.RAND⟫)⟫, pub "5G", σ.idSN⟫))
    (by simp [ue_receive_authReq_freshness_success_send_authResp])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In, mask_union] at h3
  have h3 : (⟪σ.RAND, ⟪xor(add(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)), f1(σ.k, ⟪add(σ.SqnUE, σ.dif), σ.RAND⟫)⟫,
    ⟪pub "5G", σ.idSN⟫⟫ : Bytes).Publishable tr := h3
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.SqnUE.Publishable tr ∧ σ.count.Publishable tr := h2
  obtain ⟨-, -, -, -, -, hnSqn, -, -, hndif, -⟩ := hwf
  have hRAND := tuple_args_publishableAC sig_knownAC rfl h3 (by simp) σ.RAND (by simp)
  have hsn := tuple_args_publishableAC sig_knownAC rfl h3 (by simp) ⟪pub "5G", σ.idSN⟫ (by simp)
  have hidSN := tuple_args_publishableAC sig_knownAC rfl hsn (by simp) σ.idSN (by simp)
  have hAM := tuple_args_publishableAC sig_knownAC rfl h3 (by simp)
    ⟪xor(add(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)), f1(σ.k, ⟪add(σ.SqnUE, σ.dif), σ.RAND⟫)⟫ (by simp)
  have hX := tuple_args_publishableAC sig_knownAC rfl hAM (by simp) (xor(add(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)))
    (by simp)
  have hM := tuple_args_publishableAC sig_knownAC rfl hAM (by simp) (f1(σ.k, ⟪add(σ.SqnUE, σ.dif), σ.RAND⟫))
    (by simp)
  obtain ⟨hnp, hU⟩ := g2_xor_union' (k := σ.k) (R := σ.RAND) hnSqn hndif
  have hUp := xorArgs_publishable hX _ hU
  have hdif : σ.dif.Publishable tr := by
    rw [g2_union2] at hUp; exact mkUnionN_args_publishable (by decide) (by decide) (by decide) hUp _ (by simp)
  -- the MAC in `AUTN`: an HSS of the subscriber authenticated `k`, or `k` was revealed
  have hagr : (∃ j, ActionAt tr.erase j
        (LAction.user (Action.Running σ.idHN σ.supi ⟪pub "UE", pub "HSS", ⟪pub "supi", σ.supi⟫⟫))) ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev σ.supi ⟪pub "k", σ.k⟫)) := by
    rw [hf1] at hM
    rcases mac_inv role_f1 (by decide) hM with h | h
    · exact .inl (g2_hss htr h1.1 (h.1 _ _ rfl).1)
    · exact .inr (g2_krev htr h1.1 h1.2.1 h)
  -- and the HSS's step logged `Src(RAND, AUTN)`
  have hsrc : (∃ j, ActionAt tr.erase j (LAction.user (Action.Src σ.RAND
        ⟪xor(add(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)), f1(σ.k, ⟪add(σ.SqnUE, σ.dif), σ.RAND⟫)⟫))) ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev σ.supi ⟪pub "k", σ.k⟫)) := by
    rw [hf1] at hM
    rcases mac_inv role_f1 (by decide) hM with h | h
    · exact .inl (h.1 _ _ rfl).2
    · exact .inr (g2_krev htr h1.1 h1.2.1 h)
  have hsnid : (snid σ.idSN).Publishable tr := hsn
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_receive_authReq_freshness_success_send_authResp, mask_union, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · -- `Running(supi, idSN, <'SEAF','UE','RES_star', RES_star>)`
      intro r hr
      have hr' : r = resStar σ.k σ.RAND σ.idSN := by
        simp only [tuple_cons_of_free pair_free, g2_tup1, g2_node_eq, List.cons.injEq] at hr
        simp at hr
        exact hr.symm
      refine ⟨σ.k, σ.RAND, σ.idSN, σ.supi, σ.idHN, σ.sqn_root, hr', h1.1, ?_, ?_, ?_,
        add(σ.SqnUE, σ.dif), ?_, hsrc⟩
      · simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, mask_union]
      · simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, mask_union]
      · simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, mask_union]
      · simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, mask_union, kseaf, snid]
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · intro r hr; exfalso; g2_refute hr
    · -- `Secret(<'UE', supi>, 'key', K_seaf)`
      refine ⟨fun h => absurd h (pub_ne (by decide)), fun _ => ⟨?_, .inr ⟨σ.k, σ.RAND, σ.idSN,
        xor(add(σ.SqnUE, σ.dif), f5(σ.k, σ.RAND)), σ.supi, σ.idHN, σ.sqn_root, rfl, h1.1, h1.2.1,
        by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp],
        by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp], hsnid, hX, hnp⟩⟩,
        fun h => absurd h (pub_ne (by decide))⟩
      exact g2_kseaf_inv h1.2.1.1 hRAND.1 hidSN.1 hX.1
    · -- `Secret(<'UE', supi>, 'supi', supi)`
      exact ⟨fun h => absurd h (pub_ne (by decide)), fun h => absurd h (pub_ne (by decide)),
        fun _ => ⟨h1.2.2.1.1, .inr ⟨σ.idHN, σ.k, σ.sqn_root, h1.1, h1.2.2.1,
          by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp],
          by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp]⟩⟩⟩
    · -- `Secret(<'UE', supi>, 'k', k)`
      exact ⟨fun _ => ⟨σ.supi, σ.idHN, σ.sqn_root, h1.1,
          by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp], h1.2.1⟩,
        fun h => absurd h (pub_ne (by decide)), fun h => absurd h (pub_ne (by decide))⟩
    · -- `Commit(supi, idHN, <'UE','HSS','AUTN', AUTN>)`
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · simp [ue_receive_authReq_freshness_success_send_authResp, mask_union] at hc
    · -- `Commit(supi, idHN, <'UE','HSS','supi', supi>)`: the MAC
      refine ⟨fun x _ => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩
      · rcases hagr with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_receive_authReq_freshness_success_send_authResp]⟩
      · exfalso; rcases hx with h | h <;> g2_refute h
      · exfalso; g2_refute hy
      · exfalso; g2_refute hz
      · exfalso; g2_refute hw
      · exfalso; simp [ue_receive_authReq_freshness_success_send_authResp] at hc
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · simp [ue_receive_authReq_freshness_success_send_authResp, mask_union] at hc
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · simp [ue_receive_authReq_freshness_success_send_authResp, mask_union] at hc
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · simp [ue_receive_authReq_freshness_success_send_authResp, mask_union] at hc
    · refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · simp [ue_receive_authReq_freshness_success_send_authResp, mask_union] at hc
    · trivial
    · trivial
    · trivial
  · intro c hc
    simp only [ue_receive_authReq_freshness_success_send_authResp, mask_union, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨ltkOk_later hle h1, g2_kseaf_inv (inv_later' hle h1.2.1.1) (pub_later hle hRAND).1
        (pub_later hle hidSN).1 (pub_later hle hX).1, ueAuth_later (erase_later hle) hagr, σ.RAND, _, rfl, hnp⟩
    · refine ⟨pub_later hle hUp, ?_⟩
      rw [g2_union2]
      refine pub_later hle (mkUnionN_publishable (by decide) (by decide) (by decide) ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact h2.2
      · exact hdif
  · intro o ho
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.mem_singleton] at ho
    subst ho
    obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    refine g2_resStar_pub (inv_later' hle h1.2.1.1) (pub_later hle hRAND).1 (pub_later hle hidSN).1
      ⟨j, σ.supi, σ.idSN, ?_⟩
    exact hj (Action.Running σ.supi σ.idSN ⟪pub "SEAF", pub "UE", ⟪pub "RES_star",
      resStar σ.k σ.RAND σ.idSN⟫⟫)
      (by simp [ue_receive_authReq_freshness_success_send_authResp, printed_flat, resStar, snid])⟩

theorem ue_key_confirmation_ok : RuleInvF ue_key_confirmation pubL := RuleInv.toF ⟨by
  intro σ hs fr tr _ htr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root σ.idSN σ.K_seaf)))
    (by simp [ue_key_confirmation])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr ∧ σ.K_seaf.Invariant tr ∧ ueAuth σ.supi σ.idHN σ.k tr.erase ∧
      ∃ R s, σ.K_seaf = kseaf σ.k R σ.idSN s ∧ notPair s := h1
  have h2 := hprems (Prem.linear (LFact.In f1(σ.K_seaf, pub "SEAF"))) (by simp [ue_key_confirmation])
  simp only [Prem.fact, stateInv_In] at h2
  have h2 : (f1(σ.K_seaf, pub "SEAF")).Publishable tr := h2
  -- the MAC `f1(K_seaf, 'SEAF')`: an HSS ran with the subscriber on `idSN`, or the key was revealed
  have hsn : (∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.idHN σ.supi
        ⟪pub "UE", pub "HSS", ⟪pub "snname", σ.idSN⟫⟫)) ∧
      ActionAt tr.erase j (.user (Action.Running σ.idHN σ.supi ⟪pub "UE", pub "HSS", pub "K_seaf", σ.K_seaf⟫))) ∨
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev σ.supi ⟪pub "k", σ.k⟫)) := by
    obtain ⟨R, s, eK, hnp⟩ := h1.2.2.2
    rw [eK] at ⊢
    rw [hf1] at h2
    rcases mac_inv role_f1 (by decide) h2 with h | h
    · obtain ⟨k', R', sn', s', e, hS⟩ := h.2 rfl
      rw [eK] at e hS
      obtain ⟨rfl, -, rfl, -⟩ := kseaf_inj e
      exact .inl (g2_hssSn htr h1.1.1 hS)
    · have hc := corrupt_of_canFlow h.2
      rw [eK] at hc
      rcases kseaf_corrupt hc with ⟨-, hS⟩ | hp | hp | hkc
      · exact .inl (g2_hssSn htr h1.1.1 hS)
      · exact absurd hp (g2_noResPub htr hnp).1
      · exact absurd hp (g2_noResPub htr hnp).2
      · exact .inr (g2_krevC htr h1.1.1 h1.1.2.1 hkc)
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [ue_key_confirmation], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_key_confirmation, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, fun _ _ => ?_⟩
      case refine_2 =>
        rcases hsn with ⟨j, -, hj⟩ | ⟨j, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_key_confirmation]⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · g2_refute hv
    · -- `CommitConf(supi, idHN, <'UE','HSS','snname', idSN>)`: the MAC `f1(K_seaf, 'SEAF')`
      refine ⟨?_, fun _ e => by exfalso; g2_refute e⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v _ _ => ?_⟩
      · exfalso; rcases hx with h | h | h <;> g2_refute h
      · exfalso; rcases hx with h | h <;> g2_refute h
      · exfalso; g2_refute hy
      · exfalso; g2_refute hz
      · exfalso; g2_refute hw
      · rcases hsn with ⟨j, hj, -⟩ | ⟨j, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_key_confirmation]⟩
    · -- `CommitConf(supi, idHN, <'UE','HSS','supi', supi>)`: the authentication of the earlier step
      refine ⟨?_, fun _ e => by exfalso; g2_refute e⟩
      refine ⟨fun x _ => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩
      · rcases h1.2.2 with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact .inl ⟨j, hj⟩
        · exact .inr ⟨σ.supi, σ.k, j, hj, by simp [honestIn, ue_key_confirmation]⟩
      · exfalso; rcases hx with h | h <;> g2_refute h
      · exfalso; g2_refute hy
      · exfalso; g2_refute hz
      · exfalso; g2_refute hw
      · exfalso; g2_refute hv
    · refine ⟨?_, fun _ e => by exfalso; g2_refute e⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun z hz => ?_, fun w hw => ?_, fun v hv hc => ?_⟩ <;> exfalso
      · rcases hx with h | h | h <;> g2_refute h
      · rcases hx with h | h <;> g2_refute h
      · g2_refute hy
      · g2_refute hz
      · g2_refute hw
      · g2_refute hv
    · trivial
    · trivial
    · trivial
    · trivial
  · intro o ho
    simp only [ue_key_confirmation, List.mem_singleton] at ho
    subst ho
    rw [hf1]
    exact mac_publishable role_f1 (by decide) (inv_later' hle h1.2.1) (pub_publishable "UE" tr').1
      (.inl ⟨fun s r h => absurd h.symm (pair_ne_pub _ _ _), fun h => absurd h (pub_ne (by decide))⟩)⟩

end «5G_aka».AE

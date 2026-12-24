/-
  Design document §14 item 38 (D204): the proof of `Distribution/examples/ccs18_5G/_5G_AKA_bindingChannel/proofs/Shared/AKABindPrintedSourcesProofs.lean` ported to
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-bindingChannel/5G_AKA_fix.spthy`, the copy whose multiset union is the user-defined AC symbol `add`
  (`add/2 [AC]`, element destructor `unionUD`). `x + y`, `mkUnion`, `unionArgs` and `UGood` become
  `add(x, y)`, `mkUnionN "add"`, `unionArgsN "add"` and `UGoodN "add"` (`TamarinDyLean/ProtocolProofs/ACMultiset.lean`:
  `add` is normalised as the builtin union), and Tamarin printed the copy's statements with their
  conjunctions nested to the left and some AC arguments in another order. Made by
  `scripts/port_ac_multiset.py` and adapted by hand. The original's description follows.
-/
/-
  Design document §16: the bookkeeping lemmas `dummy`, `rand_autn_src`, `sqn_ue_invariance`,
  `sqn_hss_invariance`, `sqn_ue_src`, `sqn_hss_src` and `sqn_ue_unique` of
  `examples/ccs18-5G/5G-AKA-bindingChannel/proofs/5G_aka_attack_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.spthy`,
  one of the copies of 5G AKA with binding channels (CCS'18) that Tamarin printed (flat tuples, `let`s
  expanded, other orders of AC arguments), proven as for its `5G_AKA.spthy` (`AKABindSourcesProofs.lean`),
  without
  hypotheses, from the origins of stored facts (`TamarinDyLean/Traces/Origin.lean`, the origin kit, D82)
  and the multiset normal form (`TamarinDyLean/ProtocolProofs/Multiset.lean`).

  The counters are multisets: `Sqn_UE(supi, HN, Sqn, sqn_root, count)` and `Sqn_HSS(…)` keep
  `Sqn = sqn_root + count` along their chains (associativity and commutativity of `(mkUnionN "add")` on
  normal values), and every chain starts at the `add_subscription` that logged
  `Sqn_Create(supi, HN, sqn_root)`. The UE's chain is linear, one per subscription (its `supi` is
  fresh), and its `Sqn` grows (a `Use` adds a non-empty `dif`), so a `Sqn` is used once. `Out_Src`
  receives an `aia` message, which only the HSS sends (logging `Src`) or the attacker injects.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA_fix.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ACMultiset
import TamarinDyLean.ProtocolProofs.XorNormal
import TamarinDyLean.Replay.Checks

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix»

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

-- origins of stored facts and their uniqueness (D82)
#tamarin_origin_kit

-- the roles of the theory's constructors (for `KnownEqs`)
#tamarin_proof_traces

theorem pair_free (args : List Bytes) : app sig "pair" args = node "pair" args :=
  TamarinDyLean.app_of_freeSym sig (by decide) args

set_option hygiene false in
/-- The steps behind an action `h ∈ r.actions …` of a step `hstep`: one goal per rule that logs it. -/
macro "act_origin" h:ident : tactic => `(tactic|
  (rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_servNet, init_homeNet, add_subscription, reveal_Ltk_Sym, reveal_Ltk_Sqn, reveal_Ltk_supi, reveal_sk_HN, ue_sqn_increase, ue_send_attachReq, seaf_receive_attachReq_send_air, hss_receive_air_send_aia, seaf_receive_aia_send_authReq, ue_receive_authReq_freshness_success_send_authResp, ue_receive_authReq_fail_freshness_send_sync_failure, seaf_receive_authResp_send_ac, seaf_receive_syncFailure_send_authSync, hss_receive_ac_send_aca, seaf_receive_aca, hss_receive_authSync, ue_key_confirmation, seaf_key_confirmation_check] at $h:ident))

/-! ## Multisets with exclusive or -/

theorem app_add (args : List Bytes) : app sig "add" args = mkUnionN "add" args :=
  app_acN' sig_multiset (by decide) (by decide) (by decide) sig_ac rfl (by decide) args

theorem union2 (a b : Bytes) : add(a, b) = (mkUnionN "add") [a, b] := 
  app_add [a, b]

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
theorem normal_ugood_x (hd : BytesDisjoint) {b : Bytes} (h : IsNormal sig b) : UGoodN "add" b := by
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
          hu, hx, decide_false]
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

theorem ugood (b : Bytes) (h : IsNormal sig b) : UGoodN "add" b := normal_ugood_x bytes_disjoint h

theorem normal_union {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) : IsNormal sig (add(a, b)) :=
  .app "add" [a, b] (show sig.hasSym "add" 2 = true by decide) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption)

theorem mkUnionN_flat {l1 l2 : List Bytes} (h : (l1.flatMap (unionArgsN "add")).Perm (l2.flatMap (unionArgsN "add"))) :
    (mkUnionN "add") l1 = (mkUnionN "add") l2 := by
  unfold mkUnionN
  rw [mergeSort_perm_eq h]

theorem len_pos {l : List Bytes} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

theorem unionArgs_ne_nil {b : Bytes} (h : UGoodN "add" b) : (unionArgsN "add") b ≠ [] := by
  rcases h.unionArgs_cases with he | ⟨hl, -⟩
  · rw [he]; simp
  · intro he; rw [he] at hl; simp at hl

/-- The elements of a union of two good values: theirs. -/
theorem unionArgs_mkUnion2 {a b : Bytes} (ha : UGoodN "add" a) (hb : UGoodN "add" b) :
    ((unionArgsN "add") ((mkUnionN "add") [a, b])).Perm ((unionArgsN "add") a ++ (unionArgsN "add") b) := by
  have h1 := len_pos (unionArgs_ne_nil ha)
  have h2 := len_pos (unionArgs_ne_nil hb)
  have hl : 2 ≤ ([a, b].flatMap (unionArgsN "add")).length := by simp; omega
  have hR : (mkUnionN "add") [a, b] = node "add" (([a, b].flatMap (unionArgsN "add")).mergeSort ule) := by
    unfold mkUnionN
    split
    · next x hx =>
      have := congrArg List.length hx
      rw [List.length_mergeSort, List.length_singleton] at this
      omega
    · rfl
  rw [hR, unionArgsN_self]
  simpa using List.mergeSort_perm _ _

theorem count_union2 {a b : Bytes} (ha : UGoodN "add" a) (hb : UGoodN "add" b) (x : Bytes) :
    ((unionArgsN "add") ((mkUnionN "add") [a, b])).count x = ((unionArgsN "add") a).count x + ((unionArgsN "add") b).count x := by
  rw [(unionArgs_mkUnion2 ha hb).count_eq, List.count_append]

theorem ugood_union2 {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) : UGoodN "add" ((mkUnionN "add") [a, b]) := by
  rw [← union2]; exact ugood _ (normal_union ha hb)

/-- `(a + b) + c = a + (b + c)`, for normal values. -/
theorem union_assoc {a b c : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) (hc : IsNormal sig c) :
    add(add(a, b), c) = add(a, add(b, c)) := by
  rw [union2, union2, union2, union2]
  apply mkUnionN_flat
  rw [List.perm_iff_count]
  intro x
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
  rw [count_union2 (ugood _ ha) (ugood _ hb), count_union2 (ugood _ hb) (ugood _ hc)]
  omega

/-- `d + (a + b) = a + (b + d)`, for normal values. -/
theorem union_rot {a b d : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) (hd : IsNormal sig d) :
    add(d, add(a, b)) = add(a, add(b, d)) := by
  rw [union2, union2, union2, union2]
  apply mkUnionN_flat
  rw [List.perm_iff_count]
  intro x
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
  rw [count_union2 (ugood _ ha) (ugood _ hb), count_union2 (ugood _ hb) (ugood _ hd)]
  omega

/-- `a + b = b + a`. -/
theorem union_comm' (a b : Bytes) : add(a, b) = add(b, a) := by
  rw [union2, union2]; exact mkUnionN_comm a b

/-- `d + (a + b) = a + (d + b)`, for normal values. -/
theorem union_swap {a b d : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) (hd : IsNormal sig d) :
    add(d, add(a, b)) = add(a, add(d, b)) := by
  rw [union2, union2, union2, union2]
  apply mkUnionN_flat
  rw [List.perm_iff_count]
  intro x
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
  rw [count_union2 (ugood _ ha) (ugood _ hb), count_union2 (ugood _ hd) (ugood _ hb)]
  omega

/-- The number of elements of a multiset. -/
def usize (b : Bytes) : Nat := ((unionArgsN "add") b).length

theorem usize_union {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    usize (add(a, b)) = usize a + usize b := by
  rw [usize, usize, usize, union2, (unionArgs_mkUnion2 (ugood _ ha) (ugood _ hb)).length_eq, List.length_append]

theorem usize_pos {a : Bytes} (ha : IsNormal sig a) : 0 < usize a :=
  len_pos (unionArgs_ne_nil (ugood _ ha))

theorem fresh_normal {p : Nat} {n i : Nat} (hi : i < n) : IsNormal sig ((freshVec p n)[i]) := by
  rw [freshVec_get p n i hi]; exact .fresh _ (isFresh_freshValue _)

/-! ## The counter chains -/

section Chains

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- A stored `Sqn_UE(supi, HN, S, root, count)` has `S = root + count` with normal `root` and
    `count`, and `Sqn_Create(supi, HN, root)` was logged before. -/
theorem sqnUE_inv : ∀ u : Nat, ∀ {supi HN S root count : Bytes},
    es[u]? = some (.st (.user (Fact.Sqn_UE supi HN S root count))) →
    S = add(root, count) ∧ IsNormal sig root ∧ IsNormal sig count ∧
      ∃ q ri, q < u ∧ es[q]? = some (.ev ri) ∧ LAction.user (Action.Sqn_Create supi HN root) ∈ ri.actions := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro supi HN S root count hu
    rcases origin_Sqn_UE hes hu with ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩ | ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩ |
        ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩ | ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩
    · subst h0 h1 h2 h3 h4
      refine ⟨union_comm' _ _, fresh_normal (by decide), .pub _ (isPub_pub _), p.length + add_subscription.nFresh, _,
        by omega, h.event, ?_⟩
      simp [Rule.instAt, mkInstance, add_subscription]
    · obtain ⟨u', hu', hst⟩ := ue_sqn_increase.premAt_0 h
      obtain ⟨hS, hr, hc, q, ri, hq, hqe, hqa⟩ := ih u' (by omega) hst
      subst h0 h1 h2 h3 h4
      have hm : IsNormal sig σ.m := h.wf.2.2.2.2.2
      refine ⟨by rw [hS]; exact union_assoc hr hc hm, hr, normal_union hc hm, q, ri, by omega, hqe, hqa⟩
    · obtain ⟨u', hu', hst⟩ := ue_receive_authReq_freshness_success_send_authResp.premAt_1 h
      obtain ⟨hS, hr, hc, q, ri, hq, hqe, hqa⟩ := ih u' (by omega) hst
      subst h0 h1 h2 h3 h4
      have hdif : IsNormal sig σ.dif := h.wf.2.2.2.2.2.2.2.2.1
      refine ⟨?_, hr, normal_union hc hdif, q, ri, by omega, hqe, hqa⟩
      rw [hS]; exact union_assoc hr hc hdif
    · obtain ⟨u', hu', hst⟩ := ue_receive_authReq_fail_freshness_send_sync_failure.premAt_1 h
      obtain ⟨hS, hr, hc, q, ri, hq, hqe, hqa⟩ := ih u' (by omega) hst
      subst h0 h1 h2 h3 h4
      exact ⟨hS, hr, hc, q, ri, by omega, hqe, hqa⟩

/-- A stored `Sqn_HSS(supi, HN, S, root, count)` has `S = root + count` with normal `root` and
    `count`, and `Sqn_Create(supi, HN, root)` was logged before. -/
theorem sqnHSS_inv : ∀ u : Nat, ∀ {supi HN S root count : Bytes},
    es[u]? = some (.st (.user (Fact.Sqn_HSS supi HN S root count))) →
    S = add(root, count) ∧ IsNormal sig root ∧ IsNormal sig count ∧
      ∃ q ri, q < u ∧ es[q]? = some (.ev ri) ∧ LAction.user (Action.Sqn_Create supi HN root) ∈ ri.actions := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro supi HN S root count hu
    rcases origin_Sqn_HSS hes hu with ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩ | ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩ |
        ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩
    · subst h0 h1 h2 h3 h4
      refine ⟨union_comm' _ _, fresh_normal (by decide), .pub _ (isPub_pub _), p.length + add_subscription.nFresh, _,
        by omega, h.event, ?_⟩
      simp [Rule.instAt, mkInstance, add_subscription]
    · obtain ⟨u', hu', hst⟩ := hss_receive_air_send_aia.premAt_3 h
      obtain ⟨hS, hr, hc, q, ri, hq, hqe, hqa⟩ := ih u' (by omega) hst
      subst h0 h1 h2 h3 h4
      have h1n : IsNormal sig (pub "1") := .pub _ (isPub_pub _)
      refine ⟨?_, hr, normal_union h1n hc, q, ri, by omega, hqe, hqa⟩
      rw [hS]; exact union_swap hr hc h1n
    · obtain ⟨u', hu', hst⟩ := hss_receive_authSync.premAt_1 h
      obtain ⟨hS, hr, hc, q, ri, hq, hqe, hqa⟩ := ih u' (by omega) hst
      subst h0 h1 h2 h3 h4
      have hdif : IsNormal sig σ.dif := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨?_, hr, normal_union hc hdif, q, ri, by omega, hqe, hqa⟩
      rw [hS]; exact union_assoc hr hc hdif

/-- An `Sqn_UE_Invariance(supi, HN, Sqn, root, count)` has `Sqn = root + count`, after
    `Sqn_Create(supi, HN, root)`. -/
theorem ueInvariance_origin (hd : TraceDisjoint Fact Action) {i : Nat} {supi HN Sqn root count : Bytes}
    (hi : ActionAt (build es) i (.user (Action.Sqn_UE_Invariance supi HN Sqn root count))) :
    Sqn = add(root, count) ∧ ∃ q ri, q < i ∧ es[q]? = some (.ev ri) ∧
      LAction.user (Action.Sqn_Create supi HN root) ∈ ri.actions := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hact
    obtain ⟨u', hu', hst⟩ := ue_sqn_increase.premAt_0 hstep
    obtain ⟨hS, hr, hc, q, ri, hq, hqe, hqa⟩ := sqnUE_inv hes u' hst
    refine ⟨?_, q, ri, by omega, hqe, hqa⟩
    rw [hS]; exact union_assoc hr hc hstep.wf.2.2.2.2.2
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hact
    obtain ⟨u', hu', hst⟩ := ue_receive_authReq_freshness_success_send_authResp.premAt_1 hstep
    obtain ⟨hS, hr, hc, q, ri, hq, hqe, hqa⟩ := sqnUE_inv hes u' hst
    refine ⟨?_, q, ri, by omega, hqe, hqa⟩
    rw [hS]; exact union_assoc hr hc hstep.wf.2.2.2.2.2.2.2.2.1
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hact
    obtain ⟨u', hu', hst⟩ := ue_receive_authReq_fail_freshness_send_sync_failure.premAt_1 hstep
    obtain ⟨hS, hr, hc, q, ri, hq, hqe, hqa⟩ := sqnUE_inv hes u' hst
    exact ⟨hS, q, ri, by omega, hqe, hqa⟩

/-- An `Sqn_HSS_Invariance(HN, supi, Sqn, root, count)` has `Sqn = root + count`, after
    `Sqn_Create(supi, HN, root)`. -/
theorem hssInvariance_origin (hd : TraceDisjoint Fact Action) {i : Nat} {HN supi Sqn root count : Bytes}
    (hi : ActionAt (build es) i (.user (Action.Sqn_HSS_Invariance HN supi Sqn root count))) :
    Sqn = add(root, count) ∧ ∃ q ri, q < i ∧ es[q]? = some (.ev ri) ∧
      LAction.user (Action.Sqn_Create supi HN root) ∈ ri.actions := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hact
    obtain ⟨u', hu', hst⟩ := hss_receive_air_send_aia.premAt_3 hstep
    obtain ⟨hS, hr, hc, q, ri, hq, hqe, hqa⟩ := sqnHSS_inv hes u' hst
    refine ⟨?_, q, ri, by omega, hqe, hqa⟩
    rw [hS]; exact union_swap hr hc (.pub _ (isPub_pub _))
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hact
    obtain ⟨u', hu', hst⟩ := hss_receive_authSync.premAt_1 hstep
    obtain ⟨hS, hr, hc, q, ri, hq, hqe, hqa⟩ := sqnHSS_inv hes u' hst
    refine ⟨?_, q, ri, by omega, hqe, hqa⟩
    rw [hS]; exact union_assoc hr hc hstep.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end Chains

/-! ## `aia` messages -/

theorem tag_ne {s t : String} {y y' : Bytes} {r r' : List Bytes} (hst : s ≠ t) :
    tuple sig (pub s :: y :: r) ≠ tuple sig (pub t :: y' :: r') := by
  intro h
  rw [tuple_cons_of_free pair_free, tuple_cons_of_free pair_free] at h
  have := (node_inj h).2
  simp only [List.cons.injEq] at this
  exact hst (pub_inj this.1)

/-- The HSS's `aia` message, printed flat (its `AUTN` is a pair), against a received one. -/
theorem aia_inj {a b c x f R x1 x2 AU : Bytes}
    (h : ⟪pub "aia", a, b, c, x, f⟫ = ⟪pub "aia", R, x1, x2, AU⟫) : a = R ∧ ⟪x, f⟫ = AU := by
  have h' : ⟪pub "aia", a, b, c, ⟪x, f⟫⟫ = ⟪pub "aia", R, x1, x2, AU⟫ := h
  have h1 := tuple_inj_of_free pair_free (by simp) h'
  simp only [List.cons.injEq, and_true] at h1
  exact ⟨h1.2.1, h1.2.2.2.2⟩

section Aia

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- A secure-channel message `<'aia', <R, x1, x2, AU>>`: an HSS sent it, logging `Src(R, AU)`, or
    the attacker injected it, logging `Injected`. -/
theorem sec_aia {u : Nat} {C A B R x1 x2 AU : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Sec C A B ⟪pub "aia", R, x1, x2, AU⟫)))) :
    (∃ q ri, q < u ∧ es[q]? = some (.ev ri) ∧ LAction.user (Action.Src R AU) ∈ ri.actions) ∨
    (∃ q ri, q < u ∧ es[q]? = some (.ev ri) ∧
      LAction.user (Action.Injected ⟪pub "aia", R, x1, x2, AU⟫) ∈ ri.actions) := by
  rcases origin_Sec hes hu with ⟨p, σ, hs, h, rfl, hc, h0, h1, h2⟩ | ⟨p, σ, hs, h, rfl, hc, h0, h1, h2⟩
  · obtain ⟨u2, hu2, hst⟩ := send_secure.premAt_0 h
    rw [hc, h0, h1, h2] at hst
    rcases origin_SndS hes hst with ⟨p3, σ3, hs3, h3, rfl, -, -, -, e⟩ | ⟨p3, σ3, hs3, h3, rfl, -, -, -, e⟩ |
        ⟨p3, σ3, hs3, h3, rfl, -, -, -, e⟩ | ⟨p3, σ3, hs3, h3, rfl, -, -, -, e⟩ | ⟨p3, σ3, hs3, h3, rfl, -, -, -, e⟩
    · exact absurd e (tag_ne (by decide))
    · obtain ⟨eR, eA⟩ := aia_inj e
      left
      refine ⟨p3.length + hss_receive_air_send_aia.nFresh, _, by omega, h3.event, ?_⟩
      rw [← eR, ← eA]
      simp [Rule.instAt, mkInstance, hss_receive_air_send_aia]
    · exact absurd e (tag_ne (by decide))
    · exact absurd e (tag_ne (by decide))
    · exact absurd e (tag_ne (by decide))
  · right
    refine ⟨p.length + secureChannel_compromised_in.nFresh, _, by omega, h.event, ?_⟩
    rw [← h2]
    simp [Rule.instAt, mkInstance, secureChannel_compromised_in]

end Aia

/-! ## The UE's counter chain -/

/-- The event at `e` consumes the handle `a`. -/
def Consumes (es : List (Entry Fact Action)) (e a : Nat) : Prop :=
  ∃ ri, es[e]? = some (.ev ri) ∧ a ∈ ri.linear

/-- The step whose event is at `e` stores its `Sqn_UE` at `c` (the second conclusion of
    `ue_receive_authReq_freshness_success_send_authResp`, the first of the other rules). -/
def OutUE (es : List (Entry Fact Action)) (e c : Nat) : Prop :=
  ∃ p r σ hs, StepAt rules es p r σ hs ∧ p.length + r.nFresh = e ∧
    c = e + 1 + (if r.name = "ue_receive_authReq_freshness_success_send_authResp" then 1 else 0)

theorem consumes_unique {es : List (Entry Fact Action)} (hl : LinearE es) {e1 e2 a : Nat}
    (h1 : Consumes es e1 a) (h2 : Consumes es e2 a) : e1 = e2 := by
  obtain ⟨r1, he1, hm1⟩ := h1
  obtain ⟨r2, he2, hm2⟩ := h2
  obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.1 hm1
  obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.1 hm2
  exact (hl _ _ _ _ _ _ _ he1 he2 hk1 hk2).1

theorem outUE_unique {es : List (Entry Fact Action)} {e c1 c2 : Nat} (h1 : OutUE es e c1) (h2 : OutUE es e c2) :
    c1 = c2 := by
  obtain ⟨p, r, σ, hs, h, he, rfl⟩ := h1
  obtain ⟨p', r', σ', hs', h', he', rfl⟩ := h2
  have ev := h.event
  have ev' := h'.event
  rw [he] at ev
  rw [he', ev] at ev'
  simp only [Option.some.injEq, Entry.ev.injEq] at ev'
  have hname : r.name = r'.name := congrArg RuleInstance.rule ev'
  rw [hname]

section Chain

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- Every `Sqn_UE` of `supi` descends from the `add_subscription` that generated `supi`. -/
theorem ue_root : ∀ u : Nat, ∀ {supi HN S root count : Bytes},
    es[u]? = some (.st (.user (Fact.Sqn_UE supi HN S root count))) →
    ∃ p σ hs, StepAt rules es p add_subscription σ hs ∧ p.length + add_subscription.nFresh + 1 + 1 ≤ u ∧
      supi = add_subscription.supi (freshVec p.length add_subscription.nFresh) := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro supi HN S root count hu
    rcases origin_Sqn_UE hes hu with ⟨p, σ, hs, h, rfl, h0, -⟩ | ⟨p, σ, hs, h, rfl, h0, -⟩ |
        ⟨p, σ, hs, h, rfl, h0, -⟩ | ⟨p, σ, hs, h, rfl, h0, -⟩
    · exact ⟨p, σ, hs, h, Nat.le_refl _, h0.symm⟩
    · obtain ⟨u', hu', hst⟩ := ue_sqn_increase.premAt_0 h
      obtain ⟨p', σ', hs', h', hle, he⟩ := ih u' (by omega) hst
      exact ⟨p', σ', hs', h', by omega, h0 ▸ he⟩
    · obtain ⟨u', hu', hst⟩ := ue_receive_authReq_freshness_success_send_authResp.premAt_1 h
      obtain ⟨p', σ', hs', h', hle, he⟩ := ih u' (by omega) hst
      exact ⟨p', σ', hs', h', by omega, h0 ▸ he⟩
    · obtain ⟨u', hu', hst⟩ := ue_receive_authReq_fail_freshness_send_sync_failure.premAt_1 h
      obtain ⟨p', σ', hs', h', hle, he⟩ := ih u' (by omega) hst
      exact ⟨p', σ', hs', h', by omega, h0 ▸ he⟩

/-- Where a `Sqn_UE` comes from: `add_subscription`, or a step that consumed an earlier `Sqn_UE` of
    the same `supi` with a counter that is not larger. -/
theorem ue_prod {b : Nat} {supi HN S root count : Bytes}
    (hb : es[b]? = some (.st (.user (Fact.Sqn_UE supi HN S root count)))) :
    (∃ p σ hs, StepAt rules es p add_subscription σ hs ∧ b = p.length + add_subscription.nFresh + 1 + 1 ∧
      supi = add_subscription.supi (freshVec p.length add_subscription.nFresh)) ∨
    (∃ e b' HN' S' root' count', b' < e ∧ e < b ∧ Consumes es e b' ∧ OutUE es e b ∧
      es[b']? = some (.st (.user (Fact.Sqn_UE supi HN' S' root' count'))) ∧ usize S' ≤ usize S) := by
  rcases origin_Sqn_UE hes hb with ⟨p, σ, hs, h, rfl, h0, -⟩ | ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩ |
      ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩ | ⟨p, σ, hs, h, rfl, h0, h1, h2, h3, h4⟩
  · exact .inl ⟨p, σ, hs, h, rfl, h0.symm⟩
  · right
    have hln : hs.length = 2 := by have := h.checks.1; simpa [ue_sqn_increase] using this
    match hs, hln, h with
    | [u0, u1], _, h =>
      obtain ⟨hu0, hst⟩ := h.prem _ (List.getElem_mem (n := 0) (by simp [ue_sqn_increase]))
      simp only [ue_sqn_increase, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hu0 hst
      subst h0 h1 h2 h3 h4
      refine ⟨p.length + ue_sqn_increase.nFresh, u0, _, _, _, _, by omega, by omega,
        ⟨_, h.event, by simp [Rule.instAt, mkInstance, ue_sqn_increase, Prem.isLinear]⟩,
        ⟨p, _, σ, _, h, rfl, by simp [ue_sqn_increase]⟩, hst, ?_⟩
      rw [usize_union h.wf.2.2.1 h.wf.2.2.2.2.2]; omega
  · right
    have hln : hs.length = 3 := by
      have := h.checks.1; simpa [ue_receive_authReq_freshness_success_send_authResp] using this
    match hs, hln, h with
    | [u0, u1, u2], _, h =>
      obtain ⟨hu1, hst⟩ := h.prem _ (List.getElem_mem (n := 1)
        (by simp [ue_receive_authReq_freshness_success_send_authResp]))
      simp only [ue_receive_authReq_freshness_success_send_authResp, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact] at hu1 hst
      subst h0 h1 h2 h3 h4
      refine ⟨p.length + ue_receive_authReq_freshness_success_send_authResp.nFresh, u1, _, _, _, _, by omega,
        by omega, ⟨_, h.event, by
          simp [Rule.instAt, mkInstance, ue_receive_authReq_freshness_success_send_authResp, Prem.isLinear]⟩,
        ⟨p, _, σ, _, h, rfl, by simp [ue_receive_authReq_freshness_success_send_authResp]⟩, hst, ?_⟩
      show usize σ.SqnUE ≤ usize (add(σ.SqnUE, σ.dif))
      rw [usize_union h.wf.2.2.2.2.2.1 h.wf.2.2.2.2.2.2.2.2.1]; omega
  · right
    have hln : hs.length = 4 := by
      have := h.checks.1; simpa [ue_receive_authReq_fail_freshness_send_sync_failure] using this
    match hs, hln, h with
    | [u0, u1, u2, u3], _, h =>
      obtain ⟨hu1, hst⟩ := h.prem _ (List.getElem_mem (n := 1)
        (by simp [ue_receive_authReq_fail_freshness_send_sync_failure]))
      simp only [ue_receive_authReq_fail_freshness_send_sync_failure, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact] at hu1 hst
      subst h0 h1 h2 h3 h4
      refine ⟨p.length + ue_receive_authReq_fail_freshness_send_sync_failure.nFresh, u1, _, _, _, _, by omega,
        by omega, ⟨_, h.event, by
          simp [Rule.instAt, mkInstance, ue_receive_authReq_fail_freshness_send_sync_failure, Prem.isLinear]⟩,
        ⟨p, _, σ, _, h, rfl, by simp [ue_receive_authReq_fail_freshness_send_sync_failure]⟩, hst, Nat.le_refl _⟩

/-- **The UE's counter chain is linear and does not decrease**: for `Sqn_UE` entries `a < b` of one
    `supi`, the counter of `a` is not larger, and `a` was consumed by a step whose `Sqn_UE` is not
    after `b`. -/
theorem ue_main (hl : LinearE es) : ∀ b : Nat, ∀ {supi HN S root count : Bytes},
    es[b]? = some (.st (.user (Fact.Sqn_UE supi HN S root count))) →
    ∀ a : Nat, ∀ {HN' S' root' count' : Bytes}, a < b →
    es[a]? = some (.st (.user (Fact.Sqn_UE supi HN' S' root' count'))) →
    usize S' ≤ usize S ∧ ∃ e c, Consumes es e a ∧ OutUE es e c ∧ c ≤ b := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro supi HN S root count hb a HN' S' root' count' hab ha
    rcases ue_prod hes hb with ⟨p, σ, hs, h, rfl, hsupi⟩ |
        ⟨e, b', HN'', S'', root'', count'', hb'e, heb, hcons, hout, hb', hsz⟩
    · exfalso
      obtain ⟨p', σ', hs', h', hle, hsupi'⟩ := ue_root hes a ha
      have e1 := freshVec_get p.length add_subscription.nFresh 0 (by decide)
      have e2 := freshVec_get p'.length add_subscription.nFresh 0 (by decide)
      have hf : freshValue (p.length + 0) 32 = freshValue (p'.length + 0) 32 := by
        rw [← e1, ← e2]; exact hsupi.symm.trans hsupi'
      have := (h.fresh_unique rule_names_nodup h' (by decide) (by decide) hf).1
      omega
    · rcases Nat.lt_trichotomy a b' with hlt | rfl | hgt
      · obtain ⟨hs1, e1, c1, hc1, ho1, hcb⟩ := ih b' (by omega) hb' a hlt ha
        exact ⟨Nat.le_trans hs1 hsz, e1, c1, hc1, ho1, by omega⟩
      · rw [hb'] at ha
        simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.Sqn_UE.injEq] at ha
        obtain ⟨-, -, rfl, -, -⟩ := ha
        exact ⟨hsz, e, b, hcons, hout, Nat.le_refl _⟩
      · obtain ⟨-, e1, c1, hc1, ho1, hca⟩ := ih a hab ha b' hgt hb'
        have := consumes_unique hl hc1 hcons
        subst this
        have := outUE_unique ho1 hout
        omega

/-- A `Use(supi, HN, X)` at `j`: its step consumed a `Sqn_UE` of `supi` with a smaller counter, and
    stored `Sqn_UE(supi, HN, X, …)` at `j + 2`; the entries `j + 1` and `j + 2` are not events. -/
theorem ue_use (hd : TraceDisjoint Fact Action) {j : Nat} {supi HN X : Bytes}
    (hj : ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN X))) :
    ∃ a HN' S root count, Consumes es j a ∧ OutUE es j (j + 2) ∧
      es[a]? = some (.st (.user (Fact.Sqn_UE supi HN' S root count))) ∧ usize S < usize X ∧
      (∃ root' count', es[j + 2]? = some (.st (.user (Fact.Sqn_UE supi HN X root' count')))) ∧
      (∃ ri, es[j]? = some (.ev ri)) ∧ (∀ k ri, j < k → k ≤ j + 2 → es[k]? ≠ some (.ev ri)) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact
  obtain ⟨rfl, rfl, rfl⟩ := hact
  have hln : hs.length = 3 := by
    have := hstep.checks.1; simpa [ue_receive_authReq_freshness_success_send_authResp] using this
  have hc0 := hstep.conc 0 (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have hc1 := hstep.conc 1 (by simp [ue_receive_authReq_freshness_success_send_authResp])
  have hn : ue_receive_authReq_freshness_success_send_authResp.nFresh = 0 := rfl
  match hs, hln, hstep, hri with
  | [u0, u1, u2], _, h, hri =>
    obtain ⟨hu1, hst⟩ := h.prem _ (List.getElem_mem (n := 1)
      (by simp [ue_receive_authReq_freshness_success_send_authResp]))
    simp only [ue_receive_authReq_freshness_success_send_authResp, List.zip_cons_cons, List.zip_nil_right,
      List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact] at hu1 hst
    refine ⟨u1, _, _, _, _, ⟨_, h.event, by
        simp [Rule.instAt, mkInstance, ue_receive_authReq_freshness_success_send_authResp, Prem.isLinear]⟩,
      ⟨pre, _, σ, _, h, rfl, by simp [ue_receive_authReq_freshness_success_send_authResp]⟩, hst, ?_,
      ⟨_, _, by rw [show pre.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 2 =
        pre.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 1 by omega, hc1]; rfl⟩,
      ⟨_, hri⟩, ?_⟩
    · show usize σ.SqnUE < usize (add(σ.SqnUE, σ.dif))
      rw [usize_union h.wf.2.2.2.2.2.1 h.wf.2.2.2.2.2.2.2.2.1]
      have := usize_pos h.wf.2.2.2.2.2.2.2.2.1
      omega
    · intro k ri hk1 hk2 he
      have hk : k = pre.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0 ∨
          k = pre.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 1 := by omega
      rcases hk with rfl | rfl
      · rw [hc0] at he; cases he
      · rw [hc1] at he; cases he

end Chain

/-! ## The lemmas -/

/-- **`dummy`**: `not(F)`. -/
theorem dummy_proof : dummy := by
  intro _ _ _ _ h; exact h

/-- **`sqn_ue_invariance`**: along the UE's counter chain, `Sqn = sqn_root + count`. -/
theorem sqn_ue_invariance_proof : sqn_ue_invariance := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ supi HN Sqn root _ count _ i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  rw [(ueInvariance_origin hes hd hi).1]; exact union_comm' _ _

/-- **`sqn_hss_invariance`**: along the HSS's counter chain, `Sqn = sqn_root + count`. -/
theorem sqn_hss_invariance_proof : sqn_hss_invariance := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ HN supi Sqn root _ count _ i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  rw [(hssInvariance_origin hes hd hi).1]; exact union_comm' _ _

/-- **`sqn_ue_src`**: the UE's counter chain starts at `Sqn_Create`. -/
theorem sqn_ue_src_proof : sqn_ue_src := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ supi HN Sqn root count i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨-, q, ri, hq, hqe, hqa⟩ := ueInvariance_origin hes hd hi
  exact ⟨q, (actionAt_build hd es q _).2 ⟨ri, hqe, hqa⟩, hq⟩

/-- **`sqn_hss_src`**: the HSS's counter chain starts at `Sqn_Create`. -/
theorem sqn_hss_src_proof : sqn_hss_src := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ HN supi Sqn root count i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨-, q, ri, hq, hqe, hqa⟩ := hssInvariance_origin hes hd hi
  exact ⟨q, (actionAt_build hd es q _).2 ⟨ri, hqe, hqa⟩, hq⟩

/-- **`rand_autn_src`**: the SEAF's `aia` message came from an HSS (`Src`) or was injected. -/
theorem rand_autn_src_proof : rand_autn_src := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ RAND AUTN i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact
  obtain ⟨rfl, rfl⟩ := hact
  obtain ⟨u, hu, hst⟩ := seaf_receive_aia_send_authReq.premAt_1 hstep
  obtain ⟨p1, σ1, hs1, h1, rfl, ec, e0, e1, e2⟩ := origin_RcvS hes hst
  obtain ⟨u1, hu1, hst1⟩ := receive_secure.premAt_0 h1
  rw [ec, e0, e1, e2] at hst1
  rcases sec_aia hes hst1 with ⟨q, ri, hq, hqe, hqa⟩ | ⟨q, ri, hq, hqe, hqa⟩
  · exact .inl ⟨q, (actionAt_build hd es q _).2 ⟨ri, hqe, hqa⟩, by omega⟩
  · exact .inr ⟨q, _, _, (actionAt_build hd es q _).2 ⟨ri, hqe, hqa⟩, by omega⟩

/-- **`sqn_ue_unique`**: a `Use` adds a non-empty `dif` to the UE's counter, which never decreases
    along its one chain, so two `Use` of one counter value are one step. -/
theorem sqn_ue_unique_proof : sqn_ue_unique := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr hlin _ supi HN X i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  have key : ∀ i j, i < j → ActionAt (build es) i (.user (Action.Sqn_UE_Use supi HN X)) →
      ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN X)) → False := by
    intro i j hij hi hj
    obtain ⟨ai, _, _, _, _, _, hoi, _, _, ⟨ri', ci', hci⟩, _, hnoi⟩ := ue_use hes hd hi
    obtain ⟨aj, HNj, Sj, rootj, countj, hcj, hoj, haj, hszj, _, ⟨rj, hevj⟩, _⟩ := ue_use hes hd hj
    rcases Nat.lt_or_ge aj (i + 2) with hlt | hge
    · obtain ⟨-, e1, c1, hc1, ho1, hc1le⟩ := ue_main hes hl (i + 2) hci aj hlt haj
      have he1 := consumes_unique hl hc1 hcj
      rw [he1] at ho1
      have hc1j := outUE_unique ho1 hoj
      have hj1 : j ≠ i + 1 := fun h => hnoi j rj (by omega) (by omega) hevj
      have hj2 : j ≠ i + 2 := fun h => hnoi j rj (by omega) (by omega) hevj
      omega
    · rcases Nat.lt_or_eq_of_le hge with hlt | heq
      · obtain ⟨hsz, -⟩ := ue_main hes hl aj haj (i + 2) hlt hci
        omega
      · subst heq
        rw [hci] at haj
        simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.Sqn_UE.injEq] at haj
        obtain ⟨-, -, rfl, -, -⟩ := haj
        omega
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

end «5G_aka_fix»

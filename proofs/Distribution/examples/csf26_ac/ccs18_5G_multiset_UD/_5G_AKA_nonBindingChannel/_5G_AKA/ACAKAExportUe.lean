/- The counter argument of AKAPrintedSourcesProofs, the cancellation lemma of
AKAFixLabelProofs and the confirmation origin argument of AKABindOrigin, specialized
to the printed non-binding models and the UE's commitment to the HSS. -/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAExportHelpers

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».AE
namespace Orig

theorem len_pos {l : List Bytes} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

/-- The elements of a union of two good values: theirs. -/
theorem unionArgs_mkUnion2 {a b : Bytes} (ha : UGoodN "add" a) (hb : UGoodN "add" b) :
    ((unionArgsN "add") (mkUnionN "add" [a, b])).Perm ((unionArgsN "add") a ++ (unionArgsN "add") b) := by
  have h1 := len_pos (g2_unionArgs_ne_nil ha)
  have h2 := len_pos (g2_unionArgs_ne_nil hb)
  have hl : 2 ≤ ([a, b].flatMap (unionArgsN "add")).length := by simp; omega
  have hR : mkUnionN "add" [a, b] = node "add" (([a, b].flatMap (unionArgsN "add")).mergeSort ule) := by
    unfold mkUnionN
    split
    · next x hx =>
      have := congrArg List.length hx
      rw [List.length_mergeSort, List.length_singleton] at this
      omega
    · rfl
  rw [hR, unionArgsN_self]
  simpa using List.mergeSort_perm _ _

/-- The number of elements of a multiset. -/
def usize (b : Bytes) : Nat := ((unionArgsN "add") b).length

theorem usize_union {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) :
    usize (add(a, b)) = usize a + usize b := by
  rw [usize, usize, usize, g2_union2, (unionArgs_mkUnion2 (g2_normal_ugood ha) (g2_normal_ugood hb)).length_eq, List.length_append]

theorem usize_pos {a : Bytes} (ha : IsNormal sig a) : 0 < usize a :=
  len_pos (g2_unionArgs_ne_nil (g2_normal_ugood ha))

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

/-- Two uses of one subscriber counter are the very same event. -/
theorem one_use {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (supi HN X : Bytes) (i j : Nat)
    (both : ActionAt (build es) i (.user (Action.Sqn_UE_Use supi HN X)) ∧
            ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN X))) : i = j := by
  have hd := trace_disjoint
  obtain ⟨hi, hj⟩ := both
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

/-- A sum of two distinct values that are their own only elements is a sum node of just these two. -/
theorem mkXor2_perm {a b : Bytes} (xa : XAtom a) (xb : XAtom b) (hne : a ≠ b) :
    ∃ L, mkXor [a, b] = node "xor" L ∧ L.Perm [a, b] := by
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
    exact ⟨[x, y], rfl, hp⟩

/-- `SQN ⊕ AK` determines a counter `SQN` that is a multiset union (`AK` is an `f5`). -/
theorem sqn_xor_cancel {S S' k R : Bytes} {L L' : List Bytes} (hS : S = node "add" L) (hS' : S' = node "add" L')
    (e : xor(S, f5(k, R)) = xor(S', f5(k, R))) : S = S' := by
  have x1 : XAtom (f5(k, R)) := by rw [hf5]; exact xorArgs_node (by decide) (by decide)
  have xS : XAtom S := by rw [hS]; exact xorArgs_node (by decide) (by decide)
  have xS' : XAtom S' := by rw [hS']; exact xorArgs_node (by decide) (by decide)
  have hne : S ≠ f5(k, R) := by rw [hf5, hS]; intro h; exact absurd (node_inj h).1 (by decide)
  have hne' : S' ≠ f5(k, R) := by rw [hf5, hS']; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨L1, h1, hp1⟩ := mkXor2_perm xS x1 hne
  obtain ⟨L2, h2, hp2⟩ := mkXor2_perm xS' x1 hne'
  rw [xor2, xor2, h1, h2] at e
  have e12 := (node_inj e).2
  subst e12
  have hm : S ∈ [S', f5(k, R)] := (hp1.symm.trans hp2).subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm.resolve_right hne

section
variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

/-- The invariant of a stored fact, on the trace. -/
theorem stored_es {es : List (Entry Fact Action)} (hes : trP.erase = build es) {k : Nat} {f : Fact}
    (hk : es[k]? = some (.st (.user f))) : FactInv.inv f trP := by
  have h := stored_inv hinv (i := k) (f := LFact.user f) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact FactInv.inv_later f _ _ (Trace.prefix_le trP k) h

theorem ue_conf_unique (hd : TraceDisjoint Fact Action) {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hl : LinearE es) (hes_eq : trP.erase = build es)
    (huniq : ∀ (supi HN Sqn : Bytes) (i j : Nat), ActionAt (build es) i (.user (Action.Sqn_UE_Use supi HN Sqn)) ∧
      ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN Sqn)) → i = j)
    {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.CommitConf a2 b2 ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 := by
  -- the UE step behind a confirmation: its `St_2_UE`, the step that stored it, and its subscription
  have up : ∀ {i : Nat} {a b : Bytes},
      ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫)) →
      ∃ (pre : List (Entry Fact Action)) (σ : ue_key_confirmation.Vars) (x0 x1 : Nat)
        (pρ : List (Entry Fact Action)) (ρ : ue_receive_authReq_freshness_success_send_authResp.Vars)
        (hsρ : List Nat),
        StepAt rules es pre ue_key_confirmation σ [x0, x1] ∧ i = pre.length + ue_key_confirmation.nFresh ∧
        StepAt rules es pρ ue_receive_authReq_freshness_success_send_authResp ρ hsρ ∧
        x0 = pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0 ∧
        t = kseaf ρ.k ρ.RAND ρ.idSN (xor(f5(ρ.k, ρ.RAND), add(ρ.SqnUE, ρ.dif))) ∧
        subRel ρ.supi ρ.idHN ρ.k ρ.sqn_root trP.erase := by
    intro i a b h
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    act_origin hact <;> tag_simp hact
    obtain ⟨-, -, rfl⟩ := hact
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [ue_key_confirmation] using this
    match hs, hln, hstep with
    | [x0, x1], _, h0 =>
      obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [ue_key_confirmation]))
      simp only [ue_key_confirmation, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
      obtain ⟨pρ, ρ, hsρ, sρ, rfl, -, -, -, -, -, -, eK⟩ := origin_St_2_UE hes hu
      obtain ⟨u, -, hu1⟩ := ue_receive_authReq_freshness_success_send_authResp.premAt_0 sρ
      have hltk : ltkOk ρ.supi ρ.idHN ρ.k ρ.sqn_root trP := stored_es hinv hes_eq hu1
      exact ⟨pre, σ, _, x1, pρ, ρ, hsρ, h0, rfl, sρ, rfl, eK.symm, hltk.1⟩
  obtain ⟨pre, σ, x0, x1, pρ, ρ, hsρ, s0, rfl, sρ, rfl, et, hsub⟩ := up h1
  obtain ⟨pre', σ', x0', x1', pρ', ρ', hsρ', s0', rfl, sρ', rfl, et', hsub'⟩ := up h2
  have hn := sρ.wf
  have hn' := sρ'.wf
  simp only [ue_receive_authReq_freshness_success_send_authResp] at hn hn'
  obtain ⟨-, -, -, -, -, hn1, -, -, hn2, -⟩ := hn
  obtain ⟨-, -, -, -, -, hn1', -, -, hn2', -⟩ := hn'
  obtain ⟨ek, eR, -, masked⟩ := kseaf_inj (et.symm.trans et')
  obtain ⟨_, n⟩ := g2_union_node hn1 hn2
  obtain ⟨_, n'⟩ := g2_union_node hn1' hn2'
  rw [← ek, ← eR, mask_union, mask_union] at masked
  have eS := sqn_xor_cancel n n' masked
  rw [← ek] at hsub'
  obtain ⟨es1, es2⟩ := subRel_unique hinv hsub hsub'
  have use : ∀ {pρ : List (Entry Fact Action)} {ρ : ue_receive_authReq_freshness_success_send_authResp.Vars}
      {hsρ : List Nat}, StepAt rules es pρ ue_receive_authReq_freshness_success_send_authResp ρ hsρ →
      ActionAt (build es) (pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh)
        (.user (Action.Sqn_UE_Use ρ.supi ρ.idHN (add(ρ.SqnUE, ρ.dif)))) := by
    intro pρ ρ hsρ s
    exact (actionAt_build hd es _ _).2 ⟨_, s.event, by
      simp [Rule.instAt, mkInstance, ue_receive_authReq_freshness_success_send_authResp]⟩
  have hu1 := use sρ
  have hu2 := use sρ'
  rw [← es1, ← es2, ← eS] at hu2
  have hp := huniq _ _ _ _ _ ⟨hu1, hu2⟩
  have hp' : pρ.length = pρ'.length := by omega
  have := s0.same_of_linear hl s0' (k := 0) (u := pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, ue_key_confirmation, Prem.isLinear])
    (by rw [hp']; simp [Rule.instAt, mkInstance, ue_key_confirmation, Prem.isLinear])
  omega

end

end Orig
end «5G_aka».AE

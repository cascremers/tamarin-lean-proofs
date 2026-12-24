/-
  Design document §16 (D70, D71): the 16 lemmas `Universal_VerProofV_v1…v8` and
  `Universal_VerProofY_v1…v8` of `examples/csf18-alethea/alethea_votingphase_malS_Proof_functional.spthy`, without
  hypotheses.

  The auditor reads the bulletin board over the authentic channel: an `In_A(BB, m)` comes from an
  `Out_A(BB, m)`, stored by `Setup` (the list `ySG`) or by the single `BB` step (`OneSetup`: one
  `Setup`, whose `AgSt_BB0` the `BB` step consumes, `Linear`). So both auditor steps of a lemma
  (`@a` and `@i`) read the same lists. The lemma's variables below `+` range over normal forms (D71),
  and a union of two normal forms equals a union of two non-unions only if their elements agree up to
  order (`union2_eq`): the votes are public names, the voter codes `ySG` hashes. The eight variants
  of each lemma permute the components of the proof's arguments; `codes` is then the auditor's union
  of codes, up to the order of its two elements (`mkUnion_comm`).
-/
import Distribution.examples.csf18_alethea.alethea_votingphase_malS_Proof_functional.AletheaVotMalSPF
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

/- Proof search treats `app`, the normalising constructor, as opaque (D281, design document
   §11.1 F1, §16.y): comparing two message terms never runs the normaliser. The kernel, which
   checks the proofs, is unaffected. -/
attribute [local irreducible] Tamarin.app

open DY Tamarin
open Tamarin.Notation

namespace alethea_votingphase_malS_Proof_functional

#tamarin_disjointness

/-! ## Terms -/

theorem app_union (args : List Bytes) : app sig "union" args = mkUnion args := by
  simp [Tamarin.app, sig_multiset]

theorem pair_node (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := by
  simp only [tuple]; exact TamarinDyLean.app_of_freeSym sig (by decide) _

theorem tuple2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  rw [pair_node, pair_node] at h; simpa using (node_inj h).2

theorem tag_eq {s s' : String} {a b : Bytes} (h : ⟪pub s, a⟫ = ⟪pub s', b⟫) : s = s' ∧ a = b := by
  obtain ⟨h1, h2⟩ := tuple2_inj h
  exact ⟨pub_eq_pub.1 h1, h2⟩

theorem union_arity : (sig.funs.filter (fun s => s.name == "union")).all (fun s => s.arity == 2) = true := by
  decide

theorem sig_union_arity (n : Nat) (h : sig.hasSym "union" n = true) : 2 ≤ n := by
  unfold Semantics.Signature.hasSym at h
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  have := List.all_eq_true.1 union_arity s (List.mem_filter.2 ⟨hs, by simp [hsn.1]⟩)
  simp only [beq_iff_eq] at this
  omega

theorem rhs_simple : sig.rules.all (fun r => rhsSimple r.rhs) = true := by decide

theorem ugood {b : Bytes} (h : IsNormal sig b) : UGood b :=
  normal_ugood bytes_disjoint sig_multiset sig_dh sig_xor sig_union_arity rhs_simple h

theorem pub_args {b : Bytes} (h : isPub b = true) : unionArgs b = [b] :=
  unionArgs_of_none (view_none_of_pub bytes_disjoint h)

theorem h_args (x : Bytes) : unionArgs h(x) = [h(x)] := by
  rw [TamarinDyLean.app_of_freeSym sig (f := "h") (by decide)]
  exact unionArgs_node (by decide)

/-- Two unions of two elements: of normal forms, and of non-unions. -/
theorem union2 {a b p q : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) (hp : unionArgs p = [p])
    (hq : unionArgs q = [q]) (h : union(a, b) = union(p, q)) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  rw [app_union, app_union] at h
  exact union2_eq (ugood ha) (ugood hb) hp hq h

/-! ## Origins -/

section

variable {es : List (Entry Fact Action)}

theorem prem_get {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) (k : Nat)
    (hk : k < (r.prems σ (freshVec pre.length r.nFresh)).length) :
    ∃ t, t < pre.length ∧ es[t]? = some (.st ((r.prems σ (freshVec pre.length r.nFresh))[k]).fact) := by
  have hln := hstep.checks.1
  have hk' : k < hs.length := by omega
  obtain ⟨hlt, hf⟩ := hstep.prem ((r.prems σ (freshVec pre.length r.nFresh))[k], hs[k])
    (List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩)
  exact ⟨hs[k], hlt, hf⟩

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- Another action at the event of a step is one of the step's actions. -/
theorem act_in_inst {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action}
    (h : ActionAt (build es) (pre.length + r.nFresh) (LAction.user a)) :
    a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hm⟩ := (actionAt_build trace_disjoint es _ _).1 h
  rw [hstep.event] at hri
  simp only [Option.some.injEq, Entry.ev.injEq] at hri
  subst hri
  simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq] at hm
  obtain ⟨b, hb, rfl⟩ := hm
  exact hb

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

/-- An `In_A(X, m)` was stored by `ChanIn_A` from an `!Auth(X, m)`, from an `Out_A(X, m)`. -/
theorem inA_outA (hes : ReachableE rules es) {t : Nat} {X m : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_A X m)))) : ∃ t' : Nat, es[t']? = some (.st (.user (Fact.Out_A X m))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm; done)
  simp only [ChanIn_A, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.In_A.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hstep 0 (by simp [ChanIn_A])
    simp only [ChanIn_A, List.getElem_cons_zero, Prem.fact] at ht1
    rw [hf.1, hf.2] at ht1
    obtain ⟨pre', r', σ', hs', c', hc', hstep', hf', rfl⟩ := fact_origin hes ht1
    have hm' : _ ∈ _ := List.getElem_mem hc'
    rw [hf'] at hm'
    rcases mem_rules hstep'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm'; done)
    simp only [ChanOut_A, List.length_cons, List.length_nil] at hc' hf'
    match c', hc' with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Auth.injEq] at hf'
      obtain ⟨t2, -, ht2⟩ := prem_get hstep' 0 (by simp [ChanOut_A])
      simp only [ChanOut_A, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf'.1, hf'.2] at ht2
      exact ⟨t2, ht2⟩

/-- The origin of a stored `Out_A(X, <tag, u>)`: `Setup` (index 6, `ySG`) or `BB` (index `k`). -/
theorem outA_origin (hes : ReachableE rules es) {t : Nat} {X : Bytes} {tag : String} {u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub tag, u⟫)))) :
    (∃ pre σ hs, StepAt rules es pre Setup σ hs ∧ tag = "ySG" ∧ X = pub "BB" ∧
      u = union(h(⟪pub "H1", (freshVec pre.length Setup.nFresh)[0]⟫),
        h(⟪pub "H2", (freshVec pre.length Setup.nFresh)[1]⟫))) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : BB.Vars) (hs : List Nat) (k : Nat) (hk : k < 7), StepAt rules es pre BB σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (BB.concs σ (freshVec pre.length BB.nFresh))[k]'(by simp [BB]; omega)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm; done)
  · simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp at hf
    | 6, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      obtain ⟨h1, h2⟩ := tag_eq hf.2
      exact .inl ⟨pre, σ, hs, hstep, h1.symm, hf.1.symm, h2.symm⟩
  · have hc' : c < 7 := by simpa [BB] using hc
    exact .inr ⟨pre, σ, hs, c, hc', hstep, hf.symm⟩

/-- `Out_A(X, <'votes', u>)`: the `BB` step's list of votes. -/
theorem outA_votes (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub "votes", u⟫)))) :
    ∃ pre σ hs, StepAt rules es pre BB σ hs ∧ X = σ.BB ∧ u = union(σ.vote1, σ.vote2) := by
  rcases outA_origin hes ht with ⟨-, -, -, -, h, -⟩ | ⟨pre, σ, hs, k, hk, hstep, hf⟩
  · exact absurd h (by decide)
  · match k, hk with
    | 0, _ =>
      simp only [BB, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact ⟨pre, σ, hs, hstep, hf.1, (tag_eq hf.2).2⟩
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)

/-- `Out_A(X, <'yPrime', u>)`: the `BB` step's list `yPrime`. -/
theorem outA_yPrime (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub "yPrime", u⟫)))) :
    ∃ pre σ hs, StepAt rules es pre BB σ hs ∧ X = σ.BB ∧ u = union(σ.yPrime1, σ.yPrime2) := by
  rcases outA_origin hes ht with ⟨-, -, -, -, h, -⟩ | ⟨pre, σ, hs, k, hk, hstep, hf⟩
  · exact absurd h (by decide)
  · match k, hk with
    | 3, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact ⟨pre, σ, hs, hstep, hf.1, (tag_eq hf.2).2⟩
    | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)

/-- `Out_A(X, <'codes', u>)`: the `BB` step's list of codes. -/
theorem outA_codes (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub "codes", u⟫)))) :
    ∃ pre σ hs, StepAt rules es pre BB σ hs ∧ X = σ.BB ∧ u = union(σ.code1, σ.code2) := by
  rcases outA_origin hes ht with ⟨-, -, -, -, h, -⟩ | ⟨pre, σ, hs, k, hk, hstep, hf⟩
  · exact absurd h (by decide)
  · match k, hk with
    | 4, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact ⟨pre, σ, hs, hstep, hf.1, (tag_eq hf.2).2⟩
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)

/-- `Out_A(X, <'ySG', u>)`: `Setup`'s list of voter codes. -/
theorem outA_ySG (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub "ySG", u⟫)))) :
    ∃ pre σ hs, StepAt rules es pre Setup σ hs ∧
      u = union(h(⟪pub "H1", (freshVec pre.length Setup.nFresh)[0]⟫),
        h(⟪pub "H2", (freshVec pre.length Setup.nFresh)[1]⟫)) := by
  rcases outA_origin hes ht with ⟨pre, σ, hs, hstep, -, -, hu⟩ | ⟨pre, σ, hs, k, hk, hstep, hf⟩
  · exact ⟨pre, σ, hs, hstep, hu⟩
  · match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)

/-- **One `Setup`** (`OneSetup`). -/
theorem setup_unique (hos : OneSetup (build es)) {p p' : List (Entry Fact Action)} {σ σ' : Setup.Vars}
    {hs hs' : List Nat} (h : StepAt rules es p Setup σ hs) (h' : StepAt rules es p' Setup σ' hs') :
    p.length = p'.length := by
  have e1 := act_of_step h (a := Action.Setup) (by simp [Setup])
  have e2 := act_of_step h' (a := Action.Setup) (by simp [Setup])
  have := hos _ _ ⟨e1, e2⟩
  simp only [Setup] at this
  omega

/-- A stored `AgSt_BB0`: from `Setup`, at index 4. -/
theorem agst_bb0_origin (hes : ReachableE rules es) {t : Nat} {X y : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_BB0 X y)))) :
    ∃ pre σ hs, StepAt rules es pre Setup σ hs ∧ t = pre.length + Setup.nFresh + 1 + 4 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm; done)
  simp only [Setup, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 4, _ => exact ⟨pre, σ, hs, hstep, rfl⟩
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ => simp at hf

/-- The `BB` step consumes its state `AgSt_BB0` as its first linear premise. -/
theorem bb_state {pre : List (Entry Fact Action)} {σ : BB.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre BB σ hs) :
    ∃ t, es[t]? = some (.st (.user (Fact.AgSt_BB0 σ.BB σ.ySG))) ∧ (BB.instAt σ hs pre.length).linear[0]? = some t := by
  have hln : hs.length = 8 := by have := hstep.checks.1; simpa [BB] using this
  match hs, hln with
  | [t, t1, t2, t3, t4, t5, t6, t7], _ =>
    obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [BB]))
    simp only [BB, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
    exact ⟨t, hf, by simp [Rule.instAt, mkInstance, BB, Prem.isLinear]⟩

/-- **One `BB` step**: it consumes the state that the single `Setup` stores. -/
theorem bb_unique (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : BB.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p BB σ hs) (h' : StepAt rules es p' BB σ' hs') : p.length = p'.length := by
  obtain ⟨t, ht, hlt⟩ := bb_state h
  obtain ⟨t', ht', hlt'⟩ := bb_state h'
  obtain ⟨q, σq, hsq, hstq, rfl⟩ := agst_bb0_origin hes ht
  obtain ⟨q', σq', hsq', hstq', rfl⟩ := agst_bb0_origin hes ht'
  rw [setup_unique hos hstq hstq'] at hlt
  have := (hl _ _ 0 0 _ _ _ h.event h'.event hlt hlt').1
  simp only [BB] at this
  omega

/-- Two `BB` steps store the same facts. -/
theorem bb_concs (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : BB.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p BB σ hs) (h' : StepAt rules es p' BB σ' hs') :
    σ.BB = σ'.BB ∧ union(σ.vote1, σ.vote2) = union(σ'.vote1, σ'.vote2) ∧
      union(σ.yPrime1, σ.yPrime2) = union(σ'.yPrime1, σ'.yPrime2) ∧
      union(σ.code1, σ.code2) = union(σ'.code1, σ'.code2) := by
  have hp := bb_unique hes hl hos h h'
  have e0 := h.conc_eq h' hp 0 (by simp [BB]) (by simp [BB])
  have e3 := h.conc_eq h' hp 3 (by simp [BB]) (by simp [BB])
  have e4 := h.conc_eq h' hp 4 (by simp [BB]) (by simp [BB])
  simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at e0 e3 e4
  exact ⟨e0.1, (tag_eq e0.2).2, (tag_eq e3.2).2, (tag_eq e4.2).2⟩

/-- An auditor step logs the action at `a`. -/
theorem auditor_of (hes : ReachableE rules es) {a : Nat} {act : Action}
    (hj : ActionAt (build es) a (LAction.user act)) (hact : ∀ r ∈ rules, r ≠ auditor →
      ∀ σ fr, act ∉ r.actions σ fr) :
    ∃ pre σ hs, StepAt rules es pre auditor σ hs ∧ a = pre.length + auditor.nFresh ∧
      act ∈ auditor.actions σ (freshVec pre.length auditor.nFresh) := by
  obtain ⟨pre, r, σ, hs, hstep, rfl, hm⟩ := step_of hes hj
  by_cases hr : r = auditor
  · subst hr; exact ⟨pre, σ, hs, hstep, rfl, hm⟩
  · exact absurd hm (hact r hstep.mem hr σ _)

end

/-! ## The auditor's lists -/

section Core

variable {es : List (Entry Fact Action)}

theorem auditor_wf {pre : List (Entry Fact Action)} {σ : auditor.Vars} {hs : List Nat}
    (h : StepAt rules es pre auditor σ hs) :
    IsNormal sig σ.y1 ∧ IsNormal sig σ.y2 ∧ IsNormal sig σ.v1 ∧ IsNormal sig σ.v2 ∧ IsNormal sig σ.hV1 ∧
      IsNormal sig σ.hV2 ∧ IsNormal sig σ.hY1 ∧ IsNormal sig σ.hY2 ∧ IsNormal sig σ.fstcode1 ∧
      IsNormal sig σ.sndcode1 ∧ IsNormal sig σ.fstcode2 ∧ IsNormal sig σ.sndcode2 := by
  have hw := h.wf
  simp only [auditor] at hw
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -, -⟩ := hw
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem bb_wf {pre : List (Entry Fact Action)} {σ : BB.Vars} {hs : List Nat} (h : StepAt rules es pre BB σ hs) :
    isPub σ.vote1 = true ∧ isPub σ.vote2 = true ∧ IsNormal sig σ.yPrime1 ∧ IsNormal sig σ.yPrime2 := by
  have hw := h.wf
  simp only [BB] at hw
  obtain ⟨-, -, h1, h2, -, -, -, -, h3, h4, -⟩ := hw
  exact ⟨h1, h2, h3, h4⟩

/-- What an auditor step read: the lists of the `BB` step and `Setup`'s `ySG`. -/
theorem auditor_reads (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : auditor.Vars}
    {hs : List Nat} (h : StepAt rules es pre auditor σ hs) :
    (∃ pb σb hsb, StepAt rules es pb BB σb hsb ∧ σ.BB = σb.BB ∧
      union(σ.v1, σ.v2) = union(σb.vote1, σb.vote2)) ∧
    (∃ pb σb hsb, StepAt rules es pb BB σb hsb ∧ σ.BB = σb.BB ∧
      union(σ.y1, σ.y2) = union(σb.yPrime1, σb.yPrime2)) ∧
    (∃ pb σb hsb, StepAt rules es pb BB σb hsb ∧ σ.BB = σb.BB ∧
      union(⟪σ.fstcode1, σ.sndcode1⟫, ⟪σ.fstcode2, σ.sndcode2⟫) =
        union(σb.code1, σb.code2)) ∧
    (∃ q σq hsq, StepAt rules es q Setup σq hsq ∧
      union(σ.y1, σ.y2) = union(h(⟪pub "H1", (freshVec q.length Setup.nFresh)[0]⟫),
        h(⟪pub "H2", (freshVec q.length Setup.nFresh)[1]⟫))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨t, -, ht⟩ := prem_get h 3 (by simp [auditor])
    simp only [auditor, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
    obtain ⟨t', ht'⟩ := inA_outA hes ht
    exact outA_votes hes ht'
  · obtain ⟨t, -, ht⟩ := prem_get h 2 (by simp [auditor])
    simp only [auditor, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
    obtain ⟨t', ht'⟩ := inA_outA hes ht
    exact outA_yPrime hes ht'
  · obtain ⟨t, -, ht⟩ := prem_get h 6 (by simp [auditor])
    simp only [auditor, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
    obtain ⟨t', ht'⟩ := inA_outA hes ht
    exact outA_codes hes ht'
  · obtain ⟨t, -, ht⟩ := prem_get h 1 (by simp [auditor])
    simp only [auditor, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
    obtain ⟨t', ht'⟩ := inA_outA hes ht
    exact outA_ySG hes ht'

theorem not_Vs {S A m : Bytes} : ∀ r ∈ rules, r ≠ auditor → ∀ σ fr, Action.Learn_A_Vs S A m ∉ r.actions σ fr := by
  intro r hr hne σ fr hm
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm

theorem not_YSGs {S A m : Bytes} : ∀ r ∈ rules, r ≠ auditor → ∀ σ fr, Action.Learn_A_YSGs S A m ∉ r.actions σ fr := by
  intro r hr hne σ fr hm
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm

theorem not_VerV {S A m m' m'' : Bytes} : ∀ r ∈ rules, r ≠ auditor → ∀ σ fr, Action.VerProofV S A m m' m'' ∉ r.actions σ fr := by
  intro r hr hne σ fr hm
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm

theorem not_VerY {S A m m' m'' : Bytes} : ∀ r ∈ rules, r ≠ auditor → ∀ σ fr, Action.VerProofY S A m m' m'' ∉ r.actions σ fr := by
  intro r hr hne σ fr hm
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm

theorem perm_swap {w1 w2 v1 v2 : Bytes} (h : (w1 = v1 ∧ w2 = v2) ∨ (w1 = v2 ∧ w2 = v1)) :
    (w2 = v1 ∧ w1 = v2) ∨ (w2 = v2 ∧ w1 = v1) :=
  h.elim (fun ⟨a, b⟩ => .inr ⟨b, a⟩) (fun ⟨a, b⟩ => .inl ⟨b, a⟩)

/-- **The votes' lemmas**: the `BB` step, its codes, and the auditor's view of them at `@i`. -/
theorem core_V (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {S A bb P cs xs v1 v2 codes : Bytes} {a i : Nat} (hv1 : IsNormal sig v1) (hv2 : IsNormal sig v2)
    (ha1 : ActionAt (build es) a (LAction.user (Action.Learn_A_Vs S A ⟪pub "votes", union(v1, v2)⟫)))
    (ha2 : ActionAt (build es) a (LAction.user (Action.Learn_A_Cs S A ⟪pub "codes", codes⟫)))
    (hi : ActionAt (build es) i (LAction.user (Action.VerProofV A bb P cs xs))) :
    ∃ (b : Nat) (fc1 fc2 sc1 sc2 w1 w2 h1 h2 : Bytes),
      ActionAt (build es) b (LAction.user (Action.BB_Cs bb ⟪pub "codes", codes⟫)) ∧
      (∃ n, ActionAt (build es) b (LAction.user (Action.BB_V n bb v1))) ∧
      (∃ n, ActionAt (build es) b (LAction.user (Action.BB_V n bb v2))) ∧
      cs = ⟪fc1, fc2⟫ ∧ xs = ⟪⟪w1, h1⟫, ⟪w2, h2⟫⟫ ∧
      codes = union(⟪fc1, sc1⟫, ⟪fc2, sc2⟫) ∧
      ((w1 = v1 ∧ w2 = v2) ∨ (w1 = v2 ∧ w2 = v1)) ∧
      IsNormal sig h1 ∧ IsNormal sig h2 ∧ IsNormal sig sc1 ∧ IsNormal sig sc2 := by
  obtain ⟨pa, σa, hsa, hsta, rfl, hma⟩ := auditor_of hes ha1 not_Vs
  simp only [auditor, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_A_Vs.injEq, reduceCtorEq,
    false_or] at hma
  have hva := (tag_eq hma.2.2).2
  have hca := act_in_inst hsta ha2
  simp only [auditor, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_A_Cs.injEq, reduceCtorEq,
    false_or] at hca
  have hcodesA := (tag_eq hca.2.2).2
  obtain ⟨⟨pb1, σb1, hsb1, hb1, -, hvb1⟩, -, ⟨pb2, σb2, hsb2, hb2, -, hcb2⟩, -⟩ := auditor_reads hes hsta
  obtain ⟨pi, σi, hsi, hsti, rfl, hmi⟩ := auditor_of hes hi not_VerV
  simp only [auditor, List.mem_cons, List.not_mem_nil, or_false, Action.VerProofV.injEq, reduceCtorEq,
    false_or] at hmi
  obtain ⟨-, hBBi, -, hcs, hxs⟩ := hmi
  obtain ⟨⟨pb3, σb3, hsb3, hb3, hBB3, hvb3⟩, -, ⟨pb4, σb4, hsb4, hb4, -, hcb4⟩, -⟩ := auditor_reads hes hsti
  obtain ⟨-, -, -, e12⟩ := bb_concs hes hl hos hb1 hb2
  obtain ⟨e13BB, e13v, -, -⟩ := bb_concs hes hl hos hb1 hb3
  obtain ⟨-, -, -, e14⟩ := bb_concs hes hl hos hb1 hb4
  have hBB : bb = σb1.BB := hBBi.trans (hBB3.trans e13BB.symm)
  have hcodes1 : codes = union(σb1.code1, σb1.code2) := hcodesA.trans (hcb2.trans e12.symm)
  obtain ⟨hp1, hp2, -, -⟩ := bb_wf hb1
  have hperm1 := union2 hv1 hv2 (pub_args hp1) (pub_args hp2) (hva.trans hvb1)
  obtain ⟨-, -, hnv1, hnv2, hnh1, hnh2, -, -, -, hns1, -, hns2⟩ := auditor_wf hsti
  have hperm2 := union2 hnv1 hnv2 (pub_args hp1) (pub_args hp2) (hvb3.trans e13v.symm)
  have hBBV : ∀ w, (w = σb1.vote1 ∨ w = σb1.vote2) →
      ∃ n, ActionAt (build es) (pb1.length + BB.nFresh) (LAction.user (Action.BB_V n bb w)) := by
    rintro w (rfl | rfl)
    · exact ⟨pub "1", by rw [hBB]; exact act_of_step hb1 (by simp [BB])⟩
    · exact ⟨pub "2", by rw [hBB]; exact act_of_step hb1 (by simp [BB])⟩
  refine ⟨pb1.length + BB.nFresh, σi.fstcode1, σi.fstcode2, σi.sndcode1, σi.sndcode2, σi.v1, σi.v2, σi.hV1,
    σi.hV2, ?_, hBBV v1 ?_, hBBV v2 ?_, hcs, hxs, hcodes1.trans (e14.trans hcb4.symm), ?_, hnh1, hnh2, hns1, hns2⟩
  · rw [hBB, hcodes1]; exact act_of_step hb1 (by simp [BB])
  · rcases hperm1 with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact .inl e1
    · exact .inr e1
  · rcases hperm1 with ⟨-, e2⟩ | ⟨-, e2⟩
    · exact .inr e2
    · exact .inl e2
  · rcases hperm1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hperm2 with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
      first | exact .inl ⟨f1.trans e1.symm, f2.trans e2.symm⟩ | exact .inr ⟨f1.trans e2.symm, f2.trans e1.symm⟩

/-- **The voter codes' lemmas**: as `core_V`, with `Setup`'s `ySG` and the `BB` step's `yPrime`. -/
theorem core_Y (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {S A bb P cs xs y1 y2 codes : Bytes} {a i : Nat} (hy1 : IsNormal sig y1) (hy2 : IsNormal sig y2)
    (ha1 : ActionAt (build es) a (LAction.user (Action.Learn_A_YSGs S A ⟪pub "ySG", union(y1, y2)⟫)))
    (ha2 : ActionAt (build es) a (LAction.user (Action.Learn_A_Cs S A ⟪pub "codes", codes⟫)))
    (hi : ActionAt (build es) i (LAction.user (Action.VerProofY A bb P cs xs))) :
    ∃ (b : Nat) (fc1 fc2 sc1 sc2 w1 w2 h1 h2 : Bytes),
      ActionAt (build es) b (LAction.user (Action.BB_Cs bb ⟪pub "codes", codes⟫)) ∧
      (∃ n, ActionAt (build es) b (LAction.user (Action.BB_yPrime n bb y1))) ∧
      (∃ n, ActionAt (build es) b (LAction.user (Action.BB_yPrime n bb y2))) ∧
      cs = ⟪sc1, sc2⟫ ∧ xs = ⟪⟪w1, h1⟫, ⟪w2, h2⟫⟫ ∧
      codes = union(⟪fc1, sc1⟫, ⟪fc2, sc2⟫) ∧
      ((w1 = y1 ∧ w2 = y2) ∨ (w1 = y2 ∧ w2 = y1)) ∧
      IsNormal sig h1 ∧ IsNormal sig h2 ∧ IsNormal sig fc1 ∧ IsNormal sig fc2 := by
  obtain ⟨pa, σa, hsa, hsta, rfl, hma⟩ := auditor_of hes ha1 not_YSGs
  simp only [auditor, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_A_YSGs.injEq, reduceCtorEq,
    false_or] at hma
  have hya := (tag_eq hma.2.2).2
  have hca := act_in_inst hsta ha2
  simp only [auditor, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_A_Cs.injEq, reduceCtorEq,
    false_or] at hca
  have hcodesA := (tag_eq hca.2.2).2
  obtain ⟨-, ⟨pb1, σb1, hsb1, hb1, -, hyb1⟩, ⟨pb2, σb2, hsb2, hb2, -, hcb2⟩, ⟨q, σq, hsq, hq, hyq⟩⟩ :=
    auditor_reads hes hsta
  obtain ⟨pi, σi, hsi, hsti, rfl, hmi⟩ := auditor_of hes hi not_VerY
  simp only [auditor, List.mem_cons, List.not_mem_nil, or_false, Action.VerProofY.injEq, reduceCtorEq,
    false_or] at hmi
  obtain ⟨-, hBBi, -, hcs, hxs⟩ := hmi
  obtain ⟨⟨pb3, σb3, hsb3, hb3, hBB3, -⟩, -, ⟨pb4, σb4, hsb4, hb4, -, hcb4⟩, ⟨q', σq', hsq', hq', hyq'⟩⟩ :=
    auditor_reads hes hsti
  rw [← setup_unique hos hq hq'] at hyq'
  obtain ⟨-, -, -, e12⟩ := bb_concs hes hl hos hb1 hb2
  obtain ⟨e13BB, -, -, -⟩ := bb_concs hes hl hos hb1 hb3
  obtain ⟨-, -, -, e14⟩ := bb_concs hes hl hos hb1 hb4
  have hBB : bb = σb1.BB := hBBi.trans (hBB3.trans e13BB.symm)
  have hcodes1 : codes = union(σb1.code1, σb1.code2) := hcodesA.trans (hcb2.trans e12.symm)
  obtain ⟨-, -, hyp1, hyp2⟩ := bb_wf hb1
  obtain ⟨hny1, hny2, -, -, -, -, hnh1, hnh2, hnf1, -, hnf2, -⟩ := auditor_wf hsti
  have hperm1 := union2 hy1 hy2 (h_args _) (h_args _) (hya.trans hyq)
  have hperm2 := union2 hny1 hny2 (h_args _) (h_args _) hyq'
  have hperm3 := union2 hyp1 hyp2 (h_args _) (h_args _) (hyb1.symm.trans hyq)
  have hBBY : ∀ w, (w = σb1.yPrime1 ∨ w = σb1.yPrime2) →
      ∃ n, ActionAt (build es) (pb1.length + BB.nFresh) (LAction.user (Action.BB_yPrime n bb w)) := by
    rintro w (rfl | rfl)
    · exact ⟨pub "1", by rw [hBB]; exact act_of_step hb1 (by simp [BB])⟩
    · exact ⟨pub "2", by rw [hBB]; exact act_of_step hb1 (by simp [BB])⟩
  refine ⟨pb1.length + BB.nFresh, σi.fstcode1, σi.fstcode2, σi.sndcode1, σi.sndcode2, σi.y1, σi.y2, σi.hY1,
    σi.hY2, ?_, hBBY y1 ?_, hBBY y2 ?_, hcs, hxs, hcodes1.trans (e14.trans hcb4.symm), ?_, hnh1, hnh2, hnf1, hnf2⟩
  · rw [hBB, hcodes1]; exact act_of_step hb1 (by simp [BB])
  · rcases hperm1 with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases hperm3 with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      first | exact .inl (e1.trans g1.symm) | exact .inr (e1.trans g2.symm)
  · rcases hperm1 with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rcases hperm3 with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      first | exact .inl (e2.trans g1.symm) | exact .inr (e2.trans g2.symm)
  · rcases hperm1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hperm2 with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
      first | exact .inl ⟨f1.trans e1.symm, f2.trans e2.symm⟩ | exact .inr ⟨f1.trans e2.symm, f2.trans e1.symm⟩

end Core

/-! ## The lemmas -/

theorem finish_V {tr : ExecTrace} {b : Nat} {bb codes skS v1 v2 wa wb ha hb s1 s2 n1 n2 : Bytes}
    (hbc : ActionAt tr b (LAction.user (Action.BB_Cs bb ⟪pub "codes", codes⟫)))
    (hn1 : ActionAt tr b (LAction.user (Action.BB_V n1 bb v1)))
    (hn2 : ActionAt tr b (LAction.user (Action.BB_V n2 bb v2)))
    (hcodes : codes = union(⟪cp(⟪wa, ha⟫, pk(skS)), s1⟫,
      ⟪cp(⟪wb, hb⟫, pk(skS)), s2⟫))
    (hp : (wa = v1 ∧ wb = v2) ∨ (wa = v2 ∧ wb = v1))
    (nha : IsNormal sig ha) (nhb : IsNormal sig hb) (ns1 : IsNormal sig s1) (ns2 : IsNormal sig s2) :
    ∃ b hV1, IsNormal sig hV1 ∧ ∃ hV2, IsNormal sig hV2 ∧ ∃ sndcode1, IsNormal sig sndcode1 ∧
      ∃ sndcode2, IsNormal sig sndcode2 ∧ ∃ n1 n2,
        ActionAt tr b (LAction.user (Action.BB_Cs bb ⟪pub "codes", codes⟫)) ∧
          ActionAt tr b (LAction.user (Action.BB_V n1 bb v1)) ∧
            ActionAt tr b (LAction.user (Action.BB_V n2 bb v2)) ∧
              codes = union(⟪cp(⟪v1, hV1⟫, pk(skS)), sndcode1⟫,
                ⟪cp(⟪v2, hV2⟫, pk(skS)), sndcode2⟫) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨b, ha, nha, hb, nhb, s1, ns1, s2, ns2, n1, n2, hbc, hn1, hn2, hcodes⟩
  · refine ⟨b, hb, nhb, ha, nha, s2, ns2, s1, ns1, n1, n2, hbc, hn1, hn2, ?_⟩
    rw [hcodes, app_union, app_union, mkUnion_comm]

theorem finish_Y {tr : ExecTrace} {b : Nat} {bb codes skS y1 y2 wa wb ha hb f1 f2 n1 n2 : Bytes}
    (hbc : ActionAt tr b (LAction.user (Action.BB_Cs bb ⟪pub "codes", codes⟫)))
    (hn1 : ActionAt tr b (LAction.user (Action.BB_yPrime n1 bb y1)))
    (hn2 : ActionAt tr b (LAction.user (Action.BB_yPrime n2 bb y2)))
    (hcodes : codes = union(⟪f1, cp(⟪wa, ha⟫, pk(skS))⟫,
      ⟪f2, cp(⟪wb, hb⟫, pk(skS))⟫))
    (hp : (wa = y1 ∧ wb = y2) ∨ (wa = y2 ∧ wb = y1))
    (nha : IsNormal sig ha) (nhb : IsNormal sig hb) (nf1 : IsNormal sig f1) (nf2 : IsNormal sig f2) :
    ∃ b hY1, IsNormal sig hY1 ∧ ∃ hY2, IsNormal sig hY2 ∧ ∃ fstcode1, IsNormal sig fstcode1 ∧
      ∃ fstcode2, IsNormal sig fstcode2 ∧ ∃ n1 n2,
        ActionAt tr b (LAction.user (Action.BB_Cs bb ⟪pub "codes", codes⟫)) ∧
          ActionAt tr b (LAction.user (Action.BB_yPrime n1 bb y1)) ∧
            ActionAt tr b (LAction.user (Action.BB_yPrime n2 bb y2)) ∧
              codes = union(⟪fstcode1, cp(⟪y1, hY1⟫, pk(skS))⟫,
                ⟪fstcode2, cp(⟪y2, hY2⟫, pk(skS))⟫) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨b, ha, nha, hb, nhb, f1, nf1, f2, nf2, n1, n2, hbc, hn1, hn2, hcodes⟩
  · refine ⟨b, hb, nhb, ha, nha, f2, nf2, f1, nf1, n1, n2, hbc, hn1, hn2, ?_⟩
    rw [hcodes, app_union, app_union, mkUnion_comm]

theorem Universal_VerProofV_v1_proof : Universal_VerProofV_v1 := by
  rintro tr h hlin ⟨hos, -⟩ S A x1 x2 skS - a i BB v1 hv1 v2 hv2 codes ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hs1, hs2⟩ :=
    core_V hes hl hos hv1 hv2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_V hbc hn1 hn2 hcodes hperm hh1 hh2 hs1 hs2
      | exact finish_V hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hs1 hs2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofV_v2_proof : Universal_VerProofV_v2 := by
  rintro tr h hlin ⟨hos, -⟩ S A x1 x2 skS - a i BB v1 hv1 v2 hv2 codes ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hs1, hs2⟩ :=
    core_V hes hl hos hv1 hv2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_V hbc hn1 hn2 hcodes hperm hh1 hh2 hs1 hs2
      | exact finish_V hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hs1 hs2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofV_v3_proof : Universal_VerProofV_v3 := by
  rintro tr h hlin ⟨hos, -⟩ S A x1 x2 skS - a i BB v1 hv1 v2 hv2 codes ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hs1, hs2⟩ :=
    core_V hes hl hos hv1 hv2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_V hbc hn1 hn2 hcodes hperm hh1 hh2 hs1 hs2
      | exact finish_V hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hs1 hs2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofV_v4_proof : Universal_VerProofV_v4 := by
  rintro tr h hlin ⟨hos, -⟩ S A x1 x2 skS - a i BB v1 hv1 v2 hv2 codes ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hs1, hs2⟩ :=
    core_V hes hl hos hv1 hv2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_V hbc hn1 hn2 hcodes hperm hh1 hh2 hs1 hs2
      | exact finish_V hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hs1 hs2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofV_v5_proof : Universal_VerProofV_v5 := by
  rintro tr h hlin ⟨hos, -⟩ S A x1 x2 skS - a i BB v1 hv1 v2 hv2 codes ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hs1, hs2⟩ :=
    core_V hes hl hos hv1 hv2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_V hbc hn1 hn2 hcodes hperm hh1 hh2 hs1 hs2
      | exact finish_V hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hs1 hs2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofV_v6_proof : Universal_VerProofV_v6 := by
  rintro tr h hlin ⟨hos, -⟩ S A x1 x2 skS - a i BB v1 hv1 v2 hv2 codes ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hs1, hs2⟩ :=
    core_V hes hl hos hv1 hv2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_V hbc hn1 hn2 hcodes hperm hh1 hh2 hs1 hs2
      | exact finish_V hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hs1 hs2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofV_v7_proof : Universal_VerProofV_v7 := by
  rintro tr h hlin ⟨hos, -⟩ S A x1 x2 skS - a i BB v1 hv1 v2 hv2 codes ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hs1, hs2⟩ :=
    core_V hes hl hos hv1 hv2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_V hbc hn1 hn2 hcodes hperm hh1 hh2 hs1 hs2
      | exact finish_V hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hs1 hs2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofV_v8_proof : Universal_VerProofV_v8 := by
  rintro tr h hlin ⟨hos, -⟩ S A x1 x2 skS - a i BB v1 hv1 v2 hv2 codes ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hs1, hs2⟩ :=
    core_V hes hl hos hv1 hv2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_V hbc hn1 hn2 hcodes hperm hh1 hh2 hs1 hs2
      | exact finish_V hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hs1 hs2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofY_v1_proof : Universal_VerProofY_v1 := by
  rintro tr h hlin ⟨hos, -⟩ A x1 x2 skS - i BB codes a S y1 hy1 y2 hy2 ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hf1, hf2⟩ :=
    core_Y hes hl hos hy1 hy2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_Y hbc hn1 hn2 hcodes hperm hh1 hh2 hf1 hf2
      | exact finish_Y hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hf1 hf2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofY_v2_proof : Universal_VerProofY_v2 := by
  rintro tr h hlin ⟨hos, -⟩ A x1 x2 skS - i BB codes a S y1 hy1 y2 hy2 ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hf1, hf2⟩ :=
    core_Y hes hl hos hy1 hy2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_Y hbc hn1 hn2 hcodes hperm hh1 hh2 hf1 hf2
      | exact finish_Y hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hf1 hf2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofY_v3_proof : Universal_VerProofY_v3 := by
  rintro tr h hlin ⟨hos, -⟩ A x1 x2 skS - i BB codes a S y1 hy1 y2 hy2 ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hf1, hf2⟩ :=
    core_Y hes hl hos hy1 hy2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_Y hbc hn1 hn2 hcodes hperm hh1 hh2 hf1 hf2
      | exact finish_Y hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hf1 hf2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofY_v4_proof : Universal_VerProofY_v4 := by
  rintro tr h hlin ⟨hos, -⟩ A x1 x2 skS - i BB codes a S y1 hy1 y2 hy2 ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hf1, hf2⟩ :=
    core_Y hes hl hos hy1 hy2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_Y hbc hn1 hn2 hcodes hperm hh1 hh2 hf1 hf2
      | exact finish_Y hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hf1 hf2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofY_v5_proof : Universal_VerProofY_v5 := by
  rintro tr h hlin ⟨hos, -⟩ A x1 x2 skS - i BB codes a S y1 hy1 y2 hy2 ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hf1, hf2⟩ :=
    core_Y hes hl hos hy1 hy2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_Y hbc hn1 hn2 hcodes hperm hh1 hh2 hf1 hf2
      | exact finish_Y hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hf1 hf2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofY_v6_proof : Universal_VerProofY_v6 := by
  rintro tr h hlin ⟨hos, -⟩ A x1 x2 skS - i BB codes a S y1 hy1 y2 hy2 ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hf1, hf2⟩ :=
    core_Y hes hl hos hy1 hy2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_Y hbc hn1 hn2 hcodes hperm hh1 hh2 hf1 hf2
      | exact finish_Y hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hf1 hf2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofY_v7_proof : Universal_VerProofY_v7 := by
  rintro tr h hlin ⟨hos, -⟩ A x1 x2 skS - i BB codes a S y1 hy1 y2 hy2 ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hf1, hf2⟩ :=
    core_Y hes hl hos hy1 hy2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_Y hbc hn1 hn2 hcodes hperm hh1 hh2 hf1 hf2
      | exact finish_Y hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hf1 hf2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

theorem Universal_VerProofY_v8_proof : Universal_VerProofY_v8 := by
  rintro tr h hlin ⟨hos, -⟩ A x1 x2 skS - i BB codes a S y1 hy1 y2 hy2 ⟨⟨ha1, ha2⟩, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, fc1, fc2, sc1, sc2, w1, w2, h1, h2, hbc, ⟨n1, hn1⟩, ⟨n2, hn2⟩, hcs, hxs, hcodes, hperm, hh1, hh2, hf1, hf2⟩ :=
    core_Y hes hl hos hy1 hy2 ha1 ha2 hi
  obtain ⟨rfl, rfl⟩ := tuple2_inj hcs
  obtain ⟨rfl, rfl⟩ := tuple2_inj hxs
  have hfin := by
    first
      | exact finish_Y hbc hn1 hn2 hcodes hperm hh1 hh2 hf1 hf2
      | exact finish_Y hbc hn1 hn2 hcodes (perm_swap hperm) hh2 hh1 hf1 hf2
  obtain ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', hc, hv, hw, he⟩ := hfin
  exact ⟨b', k1, m1, k2, m2, k3, m3, k4, m4, n1', n2', ⟨⟨hc, hv⟩, hw⟩, he⟩

/-! ## `indivVerif` (D71) -/

theorem tuple_cons' (x y : Bytes) (rest : List Bytes) :
    tuple sig (x :: y :: rest) = node "pair" [x, tuple sig (y :: rest)] := by
  simp only [tuple]; exact TamarinDyLean.app_of_freeSym sig (by decide) _

theorem tuple_tail {x x' : Bytes} {r r' : List Bytes} (hr : r ≠ []) (hr' : r' ≠ [])
    (h : tuple sig (x :: r) = tuple sig (x' :: r')) : x = x' ∧ tuple sig r = tuple sig r' := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hr
  obtain ⟨y', ys', rfl⟩ := List.exists_cons_of_ne_nil hr'
  rw [tuple_cons', tuple_cons'] at h
  simpa using (node_inj h).2

theorem tuple_inj' : ∀ {xs ys : List Bytes}, xs.length = ys.length → tuple sig xs = tuple sig ys → xs = ys
  | [], [], _, _ => rfl
  | [x], [y], _, h => by simpa [tuple] using h
  | x :: x' :: xs, y :: y' :: ys, hl, h => by
    obtain ⟨h1, h2⟩ := tuple_tail (by simp) (by simp) h
    have := tuple_inj' (xs := x' :: xs) (ys := y' :: ys) (by simpa using hl) h2
    rw [h1, this]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | [_], _ :: _ :: _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], hl, _ => by simp at hl

section Voter

variable {es : List (Entry Fact Action)}

theorem setup_fact (hes : ReachableE rules es) {t : Nat} {f : Fact}
    (ht : es[t]? = some (.st (.user f)))
    (hf : ∀ r ∈ rules, r ≠ Setup → ∀ σ fr, f ∉ r.concs σ fr) :
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 7),
      StepAt rules es pre Setup σ hs ∧ f = (Setup.concs σ (freshVec pre.length Setup.nFresh))[k]'(by simp [Setup]; omega) ∧
      t = pre.length + Setup.nFresh + 1 + k := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf', rfl⟩ := fact_origin hes ht
  by_cases hr : r = Setup
  · subst hr
    exact ⟨pre, σ, hs, c, by simpa [Setup] using hc, hstep, hf'.symm, rfl⟩
  · exact absurd (hf' ▸ List.getElem_mem hc) (hf r hstep.mem hr σ _)

theorem only_rule_fact (hes : ReachableE rules es) {t : Nat} {f : Fact} (r0 : Rule Fact Action)
    (ht : es[t]? = some (.st (.user f))) (hf : ∀ r ∈ rules, r ≠ r0 → ∀ σ fr, f ∉ r.concs σ fr) :
    ∃ (pre : List (Entry Fact Action)) (σ : r0.Vars) (hs : List Nat) (k : Nat)
      (hk : k < (r0.concs σ (freshVec pre.length r0.nFresh)).length),
      StepAt rules es pre r0 σ hs ∧ f = (r0.concs σ (freshVec pre.length r0.nFresh))[k] := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf', rfl⟩ := fact_origin hes ht
  by_cases hr : r = r0
  · subst hr
    exact ⟨pre, σ, hs, c, hc, hstep, hf'.symm⟩
  · exact absurd (hf' ▸ List.getElem_mem hc) (hf r hstep.mem hr σ _)

theorem inS_outS (hes : ReachableE rules es) {t : Nat} {A B x : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_S A B x)))) : ∃ t' : Nat, es[t']? = some (.st (.user (Fact.Out_S A B x))) := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes ChanIn_S ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm)
  simp only [ChanIn_S, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [ChanIn_S, List.getElem_cons_zero, Fact.In_S.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hq 0 (by simp [ChanIn_S])
    simp only [ChanIn_S, List.getElem_cons_zero, Prem.fact] at ht1
    obtain ⟨q', σ', hsq', k', hk', hq', hf'⟩ := only_rule_fact hes ChanOut_S ht1 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm)
    simp only [ChanOut_S, List.length_cons, List.length_nil] at hk'
    match k', hk' with
    | 0, _ =>
      simp only [ChanOut_S, List.getElem_cons_zero, Fact.Sec.injEq] at hf'
      obtain ⟨t2, -, ht2⟩ := prem_get hq' 0 (by simp [ChanOut_S])
      simp only [ChanOut_S, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf.1, hf.2.1, hf.2.2, hf'.1, hf'.2.1, hf'.2.2]
      exact ⟨t2, ht2⟩

theorem h1_state (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_1 σ hs) :
    ∃ (q : List (Entry Fact Action)) (σq : Setup.Vars) (hsq : List Nat) (k : Nat), StepAt rules es q Setup σq hsq ∧
      ((k = 0 ∧ σ.H = pub "H1" ∧ σ.D = pub "D1") ∨ (k = 1 ∧ σ.H = pub "H2" ∧ σ.D = pub "D2")) ∧
      es[q.length + Setup.nFresh + 1 + k]? =
        some (.st (.user (Fact.AgSt_H0 σ.H ⟪σ.D, σ.S, σ.BB, σ.vote, σ.y⟫))) := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [H_1])
  simp only [H_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, rfl⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm)
  refine ⟨q, σq, hsq, k, hq, ?_, ht⟩
  match k, hk with
  | 0, _ =>
    simp only [Setup, List.getElem_cons_zero, Fact.AgSt_H0.injEq] at hf
    have e := tuple_inj' (by simp) hf.2
    simp only [List.cons.injEq] at e
    exact .inl ⟨rfl, hf.1, e.1⟩
  | 1, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_H0.injEq] at hf
    have e := tuple_inj' (by simp) hf.2
    simp only [List.cons.injEq] at e
    exact .inr ⟨rfl, hf.1, e.1⟩
  | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [Setup] at hf

theorem h1_names (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_1 σ hs) :
    (σ.H = pub "H1" ∧ σ.D = pub "D1") ∨ (σ.H = pub "H2" ∧ σ.D = pub "D2") := by
  obtain ⟨_, _, _, _, _, hk, _⟩ := h1_state hes h
  rcases hk with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

theorem h1_same (hes : ReachableE rules es) (hos : OneSetup (build es)) {p p' : List (Entry Fact Action)}
    {σ σ' : H_1.Vars} {hs hs' : List Nat} (h : StepAt rules es p H_1 σ hs) (h' : StepAt rules es p' H_1 σ' hs')
    (hH : σ.H = σ'.H) : σ.vote = σ'.vote := by
  obtain ⟨q, σq, hsq, k, hq, hk, ht⟩ := h1_state hes h
  obtain ⟨q', σq', hsq', k', hq', hk', ht'⟩ := h1_state hes h'
  have hkk : k = k' := by
    rcases hk with ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩ <;> rcases hk' with ⟨rfl, e', -⟩ | ⟨rfl, e', -⟩
    all_goals first | rfl | (rw [hH, e'] at e; exact absurd (pub_eq_pub.1 e) (by decide))
  rw [← hkk, ← setup_unique hos hq hq', ht] at ht'
  simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.AgSt_H0.injEq] at ht'
  have e := tuple_inj' (by simp) ht'.2
  simp only [List.cons.injEq] at e
  exact e.2.2.2.1

theorem d1_names (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : D_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre D_1 σ hs) :
    (σ.D = pub "D1" ∧ σ.H = pub "H1") ∨ (σ.D = pub "D2" ∧ σ.H = pub "H2") := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [D_1])
  simp only [D_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm)
  match k, hk with
  | 2, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_D0.injEq] at hf
    have e := tuple_inj' (by simp) hf.2
    simp only [List.cons.injEq] at e
    exact .inl ⟨hf.1, e.2.2.1⟩
  | 3, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_D0.injEq] at hf
    have e := tuple_inj' (by simp) hf.2
    simp only [List.cons.injEq] at e
    exact .inr ⟨hf.1, e.2.2.1⟩
  | 0, _ | 1, _ | 4, _ | 5, _ | 6, _ => simp [Setup] at hf

theorem outS_origin (hes : ReachableE rules es) {t : Nat} {A B x : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_S A B x)))) :
    (∃ pre σ hs, StepAt rules es pre H_1 σ hs ∧ A = σ.H ∧ B = σ.D ∧ x = σ.vote) ∨
    (∃ pre σ hs, StepAt rules es pre D_1 σ hs ∧ A = σ.D ∧ B = σ.H ∧
      x = ⟪σ.H, ⟪cp(⟪σ.vote, h(⟪σ.x, σ.ind⟫)⟫, σ.pkS),
        cp(⟪h(⟪σ.H, σ.x⟫), h(σ.x)⟫, σ.pkS)⟫, σ.ind⟫) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm; done)
  · simp only [H_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_S.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, hf.1.symm, hf.2.1.symm, hf.2.2.symm⟩
  · simp only [D_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Out_S.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.1.symm, hf.2.1.symm, hf.2.2.symm⟩

theorem h2_names (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_2.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_2 σ hs) :
    (σ.H = pub "H1" ∧ σ.D = pub "D1") ∨ (σ.H = pub "H2" ∧ σ.D = pub "D2") := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [H_2])
  simp only [H_2, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σ1, hsq, k, hk, hq, hf⟩ := only_rule_fact hes H_1 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm)
  simp only [H_1, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_1, List.getElem_cons_zero, Fact.AgSt_H1.injEq] at hf
    have e := tuple_inj' (by simp) hf.2
    simp only [List.cons.injEq] at e
    rw [hf.1, e.1]
    exact h1_names hes hq
  | 1, _ => simp [H_1] at hf

end Voter

theorem indivVerif_proof : indivVerif := by
  rintro tr h hlin ⟨hos, -⟩ H S vote fstcode hfc sndcode hsc i2 i j ⟨⟨hv, hmc⟩, hlc⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  -- the voter read its code on the board
  obtain ⟨p3, r3, σ3, hs3, hst3, rfl, hm3⟩ := step_of hes hlc
  rcases mem_rules hst3.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm3; done)
  simp only [H_3, List.mem_singleton, Action.Learn_H_C.injEq] at hm3
  have hw3 := hst3.wf
  simp only [H_3] at hw3
  obtain ⟨-, -, -, -, -, -, -, -, hnO, -⟩ := hw3
  obtain ⟨t, -, ht⟩ := prem_get hst3 1 (by simp [H_3])
  simp only [H_3, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨t', ht'⟩ := inA_outA hes ht
  obtain ⟨pb, σb, hsb, hb, -, hu⟩ := outA_codes hes ht'
  -- the voter's code, from its device
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hm2⟩ := step_of hes hmc
  rcases mem_rules hst2.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hm2; done)
  simp only [H_2, List.mem_cons, List.not_mem_nil, or_false, Action.MyCode.injEq, reduceCtorEq, false_or] at hm2
  obtain ⟨u, -, hu2⟩ := prem_get hst2 1 (by simp [H_2])
  simp only [H_2, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu2
  obtain ⟨u', hu2'⟩ := inS_outS hes hu2
  obtain ⟨pd, σd, hsd, hqd, hA, hB, hcd⟩ : ∃ (pd : List (Entry Fact Action)) (σd : D_1.Vars) (hsd : List Nat),
      StepAt rules es pd D_1 σd hsd ∧ σ2.D = σd.D ∧ σ2.H = σd.H ∧
      ⟪σ2.H, σ2.code, σ2.ind⟫ = ⟪σd.H, ⟪cp(⟪σd.vote,
        h(⟪σd.x, σd.ind⟫)⟫, σd.pkS), cp(⟪h(⟪σd.H, σd.x⟫),
        h(σd.x)⟫, σd.pkS)⟫, σd.ind⟫ := by
    rcases outS_origin hes hu2' with ⟨p1, σ1, hs1, hq1, hA, -, -⟩ | h'
    · exfalso
      rcases h2_names hes hst2 with ⟨-, e⟩ | ⟨-, e⟩ <;> rcases h1_names hes hq1 with ⟨e', -⟩ | ⟨e', -⟩ <;>
        rw [e, e'] at hA <;> exact absurd (pub_eq_pub.1 hA) (by decide)
    · exact h'
  have hcode := tuple_inj' (by simp) hcd
  simp only [List.cons.injEq, and_true] at hcode
  -- the vote that the device received
  obtain ⟨w, -, hw⟩ := prem_get hqd 1 (by simp [D_1])
  simp only [D_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hw
  obtain ⟨w', hw'⟩ := inS_outS hes hw
  obtain ⟨p1, σ1, hs1, hq1, hA1, hv1⟩ : ∃ (p1 : List (Entry Fact Action)) (σ1 : H_1.Vars) (hs1 : List Nat),
      StepAt rules es p1 H_1 σ1 hs1 ∧ σd.H = σ1.H ∧ σd.vote = σ1.vote := by
    rcases outS_origin hes hw' with ⟨p1, σ1, hs1, hq1, hA1, -, hv1⟩ | ⟨pd', σd', hsd', hqd', hA', -, -⟩
    · exact ⟨p1, σ1, hs1, hq1, hA1, hv1⟩
    · exfalso
      rcases d1_names hes hqd with ⟨-, e⟩ | ⟨-, e⟩ <;> rcases d1_names hes hqd' with ⟨e', -⟩ | ⟨e', -⟩ <;>
        rw [e, e'] at hA' <;> exact absurd (pub_eq_pub.1 hA') (by decide)
  obtain ⟨pv, rv, σv, hsv, hstv, -, hmv⟩ := step_of hes hv
  rcases mem_rules hstv.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, auditor, H_3] at hmv; done)
  simp only [H_1, List.mem_cons, List.not_mem_nil, or_false, Action.Vote.injEq, reduceCtorEq, false_or] at hmv
  have hsame := h1_same hes hos hq1 hstv (by rw [← hA1, ← hB, ← hm2.1, hmv.1])
  refine ⟨σb.BB, pb.length + BB.nFresh, h(⟪σd.x, σd.ind⟫), σd.pkS, σ3.codeBBOther, hnO, ?_, ?_⟩
  · rw [hm3.2.2, hu]
    exact act_of_step hb (by simp [BB])
  · have hfs := tuple2_inj (hm2.2.trans hcode.2.1)
    rw [hfs.1, hv1, hsame, ← hmv.2]

end alethea_votingphase_malS_Proof_functional

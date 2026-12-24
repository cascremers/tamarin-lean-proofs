/-
  Design document §16 (D70, D71): `Tall_As_Rec_1…8` of
  `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_ShHh.spthy`, without hypotheses.

  The auditor `A_1` reads the bulletin board `BB` over the authentic channel: the lists `b` and `v`
  from the single `BB` step (`OneSetup`, `Linear`), and `spkDSG` from `Setup`, which logs
  `BB_pskDs`. Its patterns give the witnesses: the ballots `sg(bPrimea, sskDa) + sg(bPrimeb, sskDb)`,
  the votes `va + vb`, and, from `VerifyA2`, `bPrimea = encp(x, r, pk(sk))`. The witnesses below `+`
  must be normal (D71): `va`, `vb`, `sskDa`, `sskDb` are, as the auditor's values, and `r` is the
  randomness of a ballot that the server `S_1` posted (the `BB` step read the ballots from it), since a
  union of two normal forms determines its elements up to order (`union2_eq`). The variants permute
  the arguments of the proof; the votes are then the union in the other order (`mkUnion_comm`).
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_ShHh.Theory
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace alethea_vot_ShHh

#tamarin_disjointness

/-! ## Terms -/

theorem app_union (args : List Bytes) : app sig "union" args = mkUnion args := by
  simp [Tamarin.app, sig_multiset]

theorem pair_node (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := by
  simp only [tuple]; exact TamarinDyLean.app_of_freeSym sig (by decide) _

theorem tuple2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  rw [pair_node, pair_node] at h; simpa using (node_inj h).2

theorem tuple3_inj {a b c d e f : Bytes} (h : ⟪a, b, c⟫ = ⟪d, e, f⟫) : a = d ∧ b = e ∧ c = f := by
  have h' : ⟪a, ⟪b, c⟫⟫ = ⟪d, ⟪e, f⟫⟫ := by
    simpa only [tuple] using h
  obtain ⟨h1, h2⟩ := tuple2_inj h'
  exact ⟨h1, tuple2_inj h2⟩

theorem tag_eq {s s' : String} {a b : Bytes} (h : ⟪pub s, a⟫ = ⟪pub s', b⟫) : s = s' ∧ a = b := by
  obtain ⟨h1, h2⟩ := tuple2_inj h
  exact ⟨pub_eq_pub.1 h1, h2⟩

theorem free_node (f : String) (hf : TamarinDyLean.freeSym sig f = true) (xs : List Bytes) : app sig f xs = node f xs :=
  TamarinDyLean.app_of_freeSym sig hf xs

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

theorem sg_args (x k : Bytes) : unionArgs sg(x, k) = [sg(x, k)] := by
  rw [free_node "sg" (by decide)]; exact unionArgs_node (by decide)

theorem sg_normal {x k : Bytes} (hx : IsNormal sig x) (hk : IsNormal sig k) : IsNormal sig sg(x, k) :=
  .app "sg" [x, k] (by simp only [List.length_cons, List.length_nil]; decide) (by simp [hx, hk])

theorem sg_inj {a b c d : Bytes} (h : sg(a, b) = sg(c, d)) : a = c ∧ b = d := by
  rw [free_node "sg" (by decide), free_node "sg" (by decide)] at h; simpa using (node_inj h).2

theorem encp_inj {a b c d e f : Bytes} (h : encp(a, b, c) = encp(d, e, f)) :
    a = d ∧ b = e ∧ c = f := by
  rw [free_node "encp" (by decide), free_node "encp" (by decide)] at h; simpa using (node_inj h).2

theorem verzkp_inj {a b c d a' b' c' d' : Bytes} (h : verzkp(a, b, c, d) = verzkp(a', b', c', d')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [free_node "verzkp" (by decide), free_node "verzkp" (by decide)] at h; simpa using (node_inj h).2

/-- Two unions of two elements: of normal forms, and of signatures. -/
theorem union2_sg {a b x k y l : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b)
    (h : union(a, b) = union(sg(x, k), sg(y, l))) :
    (a = sg(x, k) ∧ b = sg(y, l)) ∨ (a = sg(y, l) ∧ b = sg(x, k)) := by
  rw [app_union, app_union] at h
  exact union2_eq (ugood ha) (ugood hb) (sg_args x k) (sg_args y l) h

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

theorem inA_outA (hes : ReachableE rules es) {t : Nat} {X m : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_A X m)))) : ∃ t' : Nat, es[t']? = some (.st (.user (Fact.Out_A X m))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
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
    rcases mem_rules hstep'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm'; done)
    simp only [ChanOut_A, List.length_cons, List.length_nil] at hc' hf'
    match c', hc' with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Auth.injEq] at hf'
      obtain ⟨t2, -, ht2⟩ := prem_get hstep' 0 (by simp [ChanOut_A])
      simp only [ChanOut_A, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf'.1, hf'.2] at ht2
      exact ⟨t2, ht2⟩

/-- A stored `Out_A(X, <tag, u>)`, from `Setup`, `S_1` or `BB`, as one of their conclusions. -/
theorem outA_origin (hes : ReachableE rules es) {t : Nat} {X : Bytes} {tag : String} {u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub tag, u⟫)))) :
    (∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 8),
      StepAt rules es pre Setup σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (Setup.concs σ (freshVec pre.length Setup.nFresh))[k]'(by simp [Setup]; omega)) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : S_1.Vars) (hs : List Nat) (k : Nat) (hk : k < 5),
      StepAt rules es pre S_1 σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (S_1.concs σ (freshVec pre.length S_1.nFresh))[k]'(by simp [S_1]; omega)) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : BB.Vars) (hs : List Nat) (k : Nat) (hk : k < 4),
      StepAt rules es pre BB σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (BB.concs σ (freshVec pre.length BB.nFresh))[k]'(by simp [BB]; omega)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
  · exact .inl ⟨pre, σ, hs, c, by simpa [Setup] using hc, hstep, hf.symm⟩
  · exact .inr (.inl ⟨pre, σ, hs, c, by simpa [S_1] using hc, hstep, hf.symm⟩)
  · exact .inr (.inr ⟨pre, σ, hs, c, by simpa [BB] using hc, hstep, hf.symm⟩)

/-- `Out_A(X, <'spkDSG', u>)`: `Setup`'s, which logs `BB_pskDs(X, <'spkDSG', u>)`. -/
theorem outA_spk (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub "spkDSG", u⟫)))) :
    ∃ b2, ActionAt (build es) b2 (LAction.user (Action.BB_pskDs X ⟪pub "spkDSG", u⟫)) := by
  rcases outA_origin hes ht with ⟨pre, σ, hs, k, hk, hstep, hf⟩ | ⟨pre, σ, hs, k, hk, hstep, hf⟩ |
    ⟨pre, σ, hs, k, hk, hstep, hf⟩
  · match k, hk with
    | 6, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      obtain ⟨rfl, hu⟩ := hf
      rw [hu]
      exact ⟨_, act_of_step hstep (by simp [Setup])⟩
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ =>
      simp [Setup] at hf
  · match k, hk with
    | 0, _ => simp [S_1] at hf
    | 1, _ | 2, _ | 3, _ | 4, _ =>
      simp only [S_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
  · match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)

/-- `Out_A(X, <'b', u>)`: the server's ballots or the `BB` step's. -/
theorem outA_b (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub "b", u⟫)))) :
    (∃ pre σ hs, StepAt rules es pre S_1 σ hs ∧ X = σ.S ∧
      u = union(sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa),
        sg(encp(σ.vb, σ.rb, pk(σ.skS)), σ.sskDb))) ∨
    (∃ pre σ hs, StepAt rules es pre BB σ hs ∧ X = σ.BB ∧ u = union(σ.ba, σ.bbb)) := by
  rcases outA_origin hes ht with ⟨pre, σ, hs, k, hk, hstep, hf⟩ | ⟨pre, σ, hs, k, hk, hstep, hf⟩ |
    ⟨pre, σ, hs, k, hk, hstep, hf⟩
  · match k, hk with
    | 6, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ => simp [Setup] at hf
  · match k, hk with
    | 0, _ => simp [S_1] at hf
    | 1, _ =>
      simp only [S_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, hf.1, (tag_eq hf.2).2⟩
    | 2, _ | 3, _ | 4, _ =>
      simp only [S_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
  · match k, hk with
    | 0, _ =>
      simp only [BB, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.1, (tag_eq hf.2).2⟩
    | 1, _ | 2, _ | 3, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)

/-- `Out_A(X, <'v', u>)`: the server's votes or the `BB` step's. -/
theorem outA_v (hes : ReachableE rules es) {t : Nat} {X u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub "v", u⟫)))) :
    (∃ pre σ hs, StepAt rules es pre S_1 σ hs ∧ X = σ.S) ∨
    (∃ pre σ hs, StepAt rules es pre BB σ hs ∧ X = σ.BB ∧ u = union(σ.va, σ.vb)) := by
  rcases outA_origin hes ht with ⟨pre, σ, hs, k, hk, hstep, hf⟩ | ⟨pre, σ, hs, k, hk, hstep, hf⟩ |
    ⟨pre, σ, hs, k, hk, hstep, hf⟩
  · match k, hk with
    | 6, _ =>
      simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ => simp [Setup] at hf
  · match k, hk with
    | 0, _ => simp [S_1] at hf
    | 3, _ =>
      simp only [S_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, hf.1⟩
    | 1, _ | 2, _ | 4, _ =>
      simp only [S_1, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)
  · match k, hk with
    | 2, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.1, (tag_eq hf.2).2⟩
    | 0, _ | 1, _ | 3, _ =>
      simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
      exact absurd (tag_eq hf.2).1 (by decide)

/-- The `Setup` step's facts: index `k`. -/
theorem setup_fact (hes : ReachableE rules es) {t : Nat} {f : Fact}
    (ht : es[t]? = some (.st (.user f)))
    (hf : ∀ r ∈ rules, r ≠ Setup → ∀ σ fr, f ∉ r.concs σ fr) :
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat) (k : Nat) (hk : k < 8),
      StepAt rules es pre Setup σ hs ∧ f = (Setup.concs σ (freshVec pre.length Setup.nFresh))[k]'(by simp [Setup]; omega) ∧
      t = pre.length + Setup.nFresh + 1 + k := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf', rfl⟩ := fact_origin hes ht
  by_cases hr : r = Setup
  · subst hr
    exact ⟨pre, σ, hs, c, by simpa [Setup] using hc, hstep, hf'.symm, rfl⟩
  · exact absurd (hf' ▸ List.getElem_mem hc) (hf r hstep.mem hr σ _)

/-- The auditor's board is `'BB'` (its state `AgSt_A0` is `Setup`'s). -/
theorem a1_board (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre A_1 σ hs) : σ.BB = pub "BB" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [A_1])
  simp only [A_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  match k, hk with
  | 4, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_A0.injEq] at hf
    exact (tuple3_inj hf.2).2.1
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ => simp [Setup] at hf

/-- The `BB` step's board is `'BB'` and its server `'S'` (its state `AgSt_BB0` is `Setup`'s). -/
theorem bb_agents (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : BB.Vars} {hs : List Nat}
    (h : StepAt rules es pre BB σ hs) : σ.BB = pub "BB" ∧ σ.S = pub "S" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [BB])
  simp only [BB, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  match k, hk with
  | 5, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_BB0.injEq] at hf
    exact ⟨hf.1, (tuple3_inj hf.2).1⟩
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ => simp [Setup] at hf

/-- The server is `'S'` (its state `AgSt_S0` is `Setup`'s). -/
theorem s1_agent (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : S_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre S_1 σ hs) : σ.S = pub "S" := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [S_1])
  simp only [S_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  match k, hk with
  | 7, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_S0.injEq] at hf
    exact hf.1
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [Setup] at hf

theorem setup_unique (hos : OneSetup (build es)) {p p' : List (Entry Fact Action)} {σ σ' : Setup.Vars}
    {hs hs' : List Nat} (h : StepAt rules es p Setup σ hs) (h' : StepAt rules es p' Setup σ' hs') :
    p.length = p'.length := by
  have e1 := act_of_step h (a := Action.Setup) (by simp [Setup])
  have e2 := act_of_step h' (a := Action.Setup) (by simp [Setup])
  have := hos _ _ ⟨e1, e2⟩
  simp only [Setup] at this
  omega

theorem bb_state {pre : List (Entry Fact Action)} {σ : BB.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre BB σ hs) :
    ∃ t, es[t]? = some (.st (.user (Fact.AgSt_BB0 σ.BB ⟪σ.S, pub "spkDSG",
      union(σ.spkDa, σ.spkDb)⟫))) ∧ (BB.instAt σ hs pre.length).linear[0]? = some t := by
  have hln : hs.length = 5 := by have := hstep.checks.1; simpa [BB] using this
  match hs, hln with
  | [t, t1, t2, t3, t4], _ =>
    obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [BB]))
    simp only [BB, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
    exact ⟨t, hf, by simp [Rule.instAt, mkInstance, BB, Prem.isLinear]⟩

theorem bb_unique (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : BB.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p BB σ hs) (h' : StepAt rules es p' BB σ' hs') : p.length = p'.length := by
  obtain ⟨t, ht, hlt⟩ := bb_state h
  obtain ⟨t', ht', hlt'⟩ := bb_state h'
  have hns : ∀ r ∈ rules, r ≠ Setup → ∀ (σ : r.Vars) fr (X y : Bytes), Fact.AgSt_BB0 X y ∉ r.concs σ fr := by
    intro r hr hne σ fr X y hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm
  obtain ⟨q, σq, hsq, k, hk, hq, hf, rfl⟩ := setup_fact hes ht (fun r hr hne σ fr => hns r hr hne σ fr _ _)
  obtain ⟨q', σq', hsq', k', hk', hq', hf', rfl⟩ := setup_fact hes ht' (fun r hr hne σ fr => hns r hr hne σ fr _ _)
  have hk5 : k = 5 := by
    match k, hk with
    | 5, _ => rfl
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ => simp [Setup] at hf
  have hk5' : k' = 5 := by
    match k', hk' with
    | 5, _ => rfl
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ => simp [Setup] at hf'
  subst hk5 hk5'
  rw [setup_unique hos hq hq'] at hlt
  have := (hl _ _ 0 0 _ _ _ h.event h'.event hlt hlt').1
  simp only [BB] at this
  omega

theorem bb_concs (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {p p' : List (Entry Fact Action)} {σ σ' : BB.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p BB σ hs) (h' : StepAt rules es p' BB σ' hs') :
    union(σ.ba, σ.bbb) = union(σ'.ba, σ'.bbb) ∧
      union(σ.va, σ.vb) = union(σ'.va, σ'.vb) := by
  have hp := bb_unique hes hl hos h h'
  have e0 := h.conc_eq h' hp 0 (by simp [BB]) (by simp [BB])
  have e2 := h.conc_eq h' hp 2 (by simp [BB]) (by simp [BB])
  simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at e0 e2
  exact ⟨(tag_eq e0.2).2, (tag_eq e2.2).2⟩

end

/-! ## The auditor's view -/

section Core

variable {es : List (Entry Fact Action)}

theorem core_T (hes : ReachableE rules es) (hl : LinearE es) (hos : OneSetup (build es))
    {A spkDSG votes ballots Z : Bytes} {a : Nat}
    (h1 : ActionAt (build es) a (LAction.user (Action.Learn_A_spkDSG A ⟪pub "spkDSG", spkDSG⟫)))
    (h3 : ActionAt (build es) a (LAction.user (Action.Learn_A_Vs A ⟪pub "v", votes⟫)))
    (h4 : ActionAt (build es) a (LAction.user (Action.Learn_A_Bs A ⟪pub "b", ballots⟫)))
    (h6 : ActionAt (build es) a (LAction.user (Action.VerifyA2 A Z))) :
    ∃ (b b2 : Nat) (bb P pa pb va vb da db K : Bytes),
      ActionAt (build es) b (LAction.user (Action.BB_rec bb ⟪pub "b", ballots⟫)) ∧
      ActionAt (build es) b (LAction.user (Action.BB_tal bb ⟪pub "v", votes⟫)) ∧
      ActionAt (build es) b2 (LAction.user (Action.BB_pskDs bb ⟪pub "spkDSG", spkDSG⟫)) ∧
      spkDSG = union(pk(da), pk(db)) ∧
      votes = union(va, vb) ∧
      ballots = union(sg(pa, da), sg(pb, db)) ∧
      Z = verzkp(P, ⟪pa, pb⟫, ⟪va, vb⟫, K) ∧
      IsNormal sig va ∧ IsNormal sig vb ∧ IsNormal sig da ∧ IsNormal sig db ∧
      (∀ x r k, pa = encp(x, r, k) → IsNormal sig r) ∧
      (∀ x r k, pb = encp(x, r, k) → IsNormal sig r) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h6
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false, Action.VerifyA2.injEq, reduceCtorEq, false_or] at hm
  have e1 := act_in_inst hst h1
  have e3 := act_in_inst hst h3
  have e4 := act_in_inst hst h4
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_A_spkDSG.injEq, Action.Learn_A_Vs.injEq,
    Action.Learn_A_Bs.injEq, reduceCtorEq, false_or] at e1 e3 e4
  have hspk := (tag_eq e1.2).2
  have hvotes := (tag_eq e3.2).2
  have hballots := (tag_eq e4.2).2
  have hw := hst.wf
  simp only [A_1] at hw
  obtain ⟨-, -, -, -, hnPa, hnDa, hnPb, hnDb, hnva, hnvb, -⟩ := hw
  have hBB := a1_board hes hst
  -- the ballots, from the `BB` step
  obtain ⟨t1, -, ht1⟩ := prem_get hst 1 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht1
  obtain ⟨t1', ht1'⟩ := inA_outA hes ht1
  rcases outA_b hes ht1' with ⟨ps, σs, hss, hs1, hX, -⟩ | ⟨pb1, σb1, hsb1, hb1, hX1, hu1⟩
  · rw [hBB, s1_agent hes hs1] at hX; exact absurd (pub_eq_pub.1 hX) (by decide)
  -- the votes, from the `BB` step
  obtain ⟨t3, -, ht3⟩ := prem_get hst 3 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht3
  obtain ⟨t3', ht3'⟩ := inA_outA hes ht3
  rcases outA_v hes ht3' with ⟨ps, σs, hss, hs1, hX⟩ | ⟨pb3, σb3, hsb3, hb3, -, hu3⟩
  · rw [hBB, s1_agent hes hs1] at hX; exact absurd (pub_eq_pub.1 hX) (by decide)
  -- `spkDSG`, from `Setup`
  obtain ⟨t5, -, ht5⟩ := prem_get hst 5 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht5
  obtain ⟨t5', ht5'⟩ := inA_outA hes ht5
  obtain ⟨b2, hb2⟩ := outA_spk hes ht5'
  -- the `BB` step read the ballots from the server
  obtain ⟨u, -, hu⟩ := prem_get hb1 1 (by simp [BB])
  simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu
  obtain ⟨u', hu'⟩ := inA_outA hes hu
  obtain ⟨hbbBB, hbbS⟩ := bb_agents hes hb1
  obtain ⟨ps, σs, hss, hs1, hsu⟩ : ∃ (ps : List (Entry Fact Action)) (σs : S_1.Vars) (hss : List Nat),
      StepAt rules es ps S_1 σs hss ∧ union(σb1.ba, σb1.bbb) =
        union(sg(encp(σs.va, σs.ra, pk(σs.skS)), σs.sskDa),
          sg(encp(σs.vb, σs.rb, pk(σs.skS)), σs.sskDb)) := by
    rcases outA_b hes hu' with ⟨ps, σs, hss, hs1, -, hsu⟩ | ⟨pb', σb', hsb', hb', hX, -⟩
    · exact ⟨ps, σs, hss, hs1, hsu⟩
    · rw [hbbS, (bb_agents hes hb').1] at hX; exact absurd (pub_eq_pub.1 hX) (by decide)
  have hw1 := hs1.wf
  simp only [S_1] at hw1
  obtain ⟨-, -, -, -, -, hnra, -, hnrb⟩ := hw1
  have hdec := union2_sg (sg_normal hnPa hnDa) (sg_normal hnPb hnDb) (hu1.trans hsu)
  have hr : ∀ p d, (sg(p, d) = sg(encp(σs.va, σs.ra, pk(σs.skS)), σs.sskDa) ∨
      sg(p, d) = sg(encp(σs.vb, σs.rb, pk(σs.skS)), σs.sskDb)) →
      ∀ x r k, p = encp(x, r, k) → IsNormal sig r := by
    rintro p d (he | he) x r k rfl
    · rw [(encp_inj (sg_inj he).1).2.1]; exact hnra
    · rw [(encp_inj (sg_inj he).1).2.1]; exact hnrb
  obtain ⟨eb, ev⟩ := bb_concs hes hl hos hb1 hb3
  refine ⟨pb1.length + BB.nFresh, b2, σ.BB, σ.p, σ.bPrimea, σ.bPrimeb, σ.va, σ.vb, σ.sskDa, σ.sskDb, σ.pkS,
    ?_, ?_, by rw [hspk]; exact hb2, hspk, hvotes, hballots, hm.2, hnva, hnvb, hnDa, hnDb, ?_, ?_⟩
  · rw [hX1, hballots, hu1]; exact act_of_step hb1 (by simp [BB])
  · rw [hX1, hvotes, hu3, ← ev]; exact act_of_step hb1 (by simp [BB])
  · exact hr _ σ.sskDa (by rcases hdec with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
  · exact hr _ σ.sskDb (by rcases hdec with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h])

end Core

theorem Tall_As_Rec_1_proof : Tall_As_Rec_1 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, hrec, htal, hpsk, hspk, ?_, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_2_proof : Tall_As_Rec_2 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, hrec, htal, hpsk, hspk, ?_, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_3_proof : Tall_As_Rec_3 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, hrec, htal, hpsk, hspk, ?_, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_4_proof : Tall_As_Rec_4 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, hrec, htal, hpsk, hspk, ?_, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_5_proof : Tall_As_Rec_5 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, hrec, htal, hpsk, hspk, ?_, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_6_proof : Tall_As_Rec_6 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, hrec, htal, hpsk, hspk, ?_, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_7_proof : Tall_As_Rec_7 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, hrec, htal, hpsk, hspk, ?_, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_8_proof : Tall_As_Rec_8 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨h1, -, h3, h4, -, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, hrec, htal, hpsk, hspk, ?_, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

/-! ## `indivVerif_b` (D71) -/

theorem tuple4_inj {a b c d a' b' c' d' : Bytes} (h : ⟪a, b, c, d⟫ = ⟪a', b', c', d'⟫) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h' : ⟪a, ⟪b, c, d⟫⟫ = ⟪a', ⟪b', c', d'⟫⟫ := by
    simpa only [tuple] using h
  obtain ⟨h1, h2⟩ := tuple2_inj h'
  exact ⟨h1, tuple3_inj h2⟩

section Voter

variable {es : List (Entry Fact Action)}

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

theorem hv0_bb (hes : ReachableE rules es) {t : Nat} {X d bb v : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H0 X ⟪d, bb, v⟫)))) : bb = pub "BB" := by
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  match k, hk with
  | 0, _ =>
    simp only [Setup, List.getElem_cons_zero, Fact.AgSt_H0.injEq] at hf
    exact (tuple3_inj hf.2).2.1
  | 1, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_H0.injEq] at hf
    exact (tuple3_inj hf.2).2.1
  | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [Setup] at hf

theorem hv1_bb (hes : ReachableE rules es) {t : Nat} {X d bb v : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H1 X ⟪d, bb, v⟫)))) : bb = pub "BB" := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes H_1 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  simp only [H_1, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_1, List.getElem_cons_zero, Fact.AgSt_H1.injEq] at hf
    obtain ⟨t', -, ht'⟩ := prem_get hq 0 (by simp [H_1])
    simp only [H_1, List.getElem_cons_zero, Prem.fact] at ht'
    rw [(tuple3_inj hf.2).2.1]
    exact hv0_bb hes ht'
  | 1, _ => simp [H_1] at hf

theorem hv2_bb (hes : ReachableE rules es) {t : Nat} {X d bb v b : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H2 X ⟪d, bb, v, b⟫)))) : bb = pub "BB" := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes H_2 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  simp only [H_2, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_2, List.getElem_cons_zero, Fact.AgSt_H2.injEq] at hf
    obtain ⟨t', -, ht'⟩ := prem_get hq 0 (by simp [H_2])
    simp only [H_2, List.getElem_cons_zero, Prem.fact] at ht'
    rw [(tuple4_inj hf.2).2.1]
    exact hv1_bb hes ht'

end Voter

theorem indivVerif_b_proof : indivVerif_b := by
  rintro tr h hlin - H b hb j bOther hbo hj
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
  simp only [H_3, List.mem_singleton, Action.Verify.injEq] at hm
  obtain ⟨t0, -, ht0⟩ := prem_get hst 0 (by simp [H_3])
  simp only [H_3, List.getElem_cons_zero, Prem.fact] at ht0
  have hBB := hv2_bb hes ht0
  obtain ⟨t, -, ht⟩ := prem_get hst 1 (by simp [H_3])
  simp only [H_3, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨t', ht'⟩ := inA_outA hes ht
  rcases outA_b hes ht' with ⟨ps, σs, hss, hs1, hX, -⟩ | ⟨pb, σb, hsb, hb1, hX, hu⟩
  · rw [hBB, s1_agent hes hs1] at hX; exact absurd (pub_eq_pub.1 hX) (by decide)
  · refine ⟨σb.BB, bOther, hbo, pb.length + BB.nFresh, ?_⟩
    rw [hm.2.2, hu]
    exact act_of_step hb1 (by simp [BB])

/-! ## `indivVerif_v` (D71) -/

section Device

variable {es : List (Entry Fact Action)}

theorem inS_outS (hes : ReachableE rules es) {t : Nat} {A B x : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_S A B x)))) : ∃ t' : Nat, es[t']? = some (.st (.user (Fact.Out_S A B x))) := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes ChanIn_S ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  simp only [ChanIn_S, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [ChanIn_S, List.getElem_cons_zero, Fact.In_S.injEq] at hf
    obtain ⟨t1, -, ht1⟩ := prem_get hq 0 (by simp [ChanIn_S])
    simp only [ChanIn_S, List.getElem_cons_zero, Prem.fact] at ht1
    obtain ⟨q', σ', hsq', k', hk', hq', hf'⟩ := only_rule_fact hes ChanOut_S ht1 (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
    simp only [ChanOut_S, List.length_cons, List.length_nil] at hk'
    match k', hk' with
    | 0, _ =>
      simp only [ChanOut_S, List.getElem_cons_zero, Fact.Sec.injEq] at hf'
      obtain ⟨t2, -, ht2⟩ := prem_get hq' 0 (by simp [ChanOut_S])
      simp only [ChanOut_S, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf.1, hf.2.1, hf.2.2, hf'.1, hf'.2.1, hf'.2.2]
      exact ⟨t2, ht2⟩

/-- An `H_1` step's state `AgSt_H0`: `Setup`'s for `'H1'` (index 0) or `'H2'` (index 1). -/
theorem h1_state (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_1 σ hs) :
    ∃ (q : List (Entry Fact Action)) (σq : Setup.Vars) (hsq : List Nat) (k : Nat), StepAt rules es q Setup σq hsq ∧
      ((k = 0 ∧ σ.H = pub "H1" ∧ σ.D = pub "D1") ∨ (k = 1 ∧ σ.H = pub "H2" ∧ σ.D = pub "D2")) ∧
      es[q.length + Setup.nFresh + 1 + k]? = some (.st (.user (Fact.AgSt_H0 σ.H ⟪σ.D, σ.BB, σ.v⟫))) := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [H_1])
  simp only [H_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, rfl⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  refine ⟨q, σq, hsq, k, hq, ?_, ht⟩
  match k, hk with
  | 0, _ =>
    simp only [Setup, List.getElem_cons_zero, Fact.AgSt_H0.injEq] at hf
    exact .inl ⟨rfl, hf.1, (tuple3_inj hf.2).1⟩
  | 1, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_H0.injEq] at hf
    exact .inr ⟨rfl, hf.1, (tuple3_inj hf.2).1⟩
  | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [Setup] at hf

theorem h1_names (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_1 σ hs) :
    (σ.H = pub "H1" ∧ σ.D = pub "D1") ∨ (σ.H = pub "H2" ∧ σ.D = pub "D2") := by
  obtain ⟨_, _, _, _, _, hk, _⟩ := h1_state hes h
  rcases hk with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

/-- **Two `H_1` steps of one voter have one vote** (the voter's single state from `Setup`). -/
theorem h1_same (hes : ReachableE rules es) (hos : OneSetup (build es)) {p p' : List (Entry Fact Action)}
    {σ σ' : H_1.Vars} {hs hs' : List Nat} (h : StepAt rules es p H_1 σ hs) (h' : StepAt rules es p' H_1 σ' hs')
    (hH : σ.H = σ'.H) : σ.v = σ'.v := by
  obtain ⟨q, σq, hsq, k, hq, hk, ht⟩ := h1_state hes h
  obtain ⟨q', σq', hsq', k', hq', hk', ht'⟩ := h1_state hes h'
  have hkk : k = k' := by
    rcases hk with ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩ <;> rcases hk' with ⟨rfl, e', -⟩ | ⟨rfl, e', -⟩
    all_goals first | rfl | (rw [hH, e'] at e; exact absurd (pub_eq_pub.1 e) (by decide))
  rw [← hkk, ← setup_unique hos hq hq', ht] at ht'
  simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.AgSt_H0.injEq] at ht'
  exact (tuple3_inj ht'.2).2.2

/-- A `D_1` step: the device `'D1'` of `'H1'` or `'D2'` of `'H2'`. -/
theorem d1_names (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : D_1.Vars} {hs : List Nat}
    (h : StepAt rules es pre D_1 σ hs) :
    (σ.D = pub "D1" ∧ σ.H = pub "H1") ∨ (σ.D = pub "D2" ∧ σ.H = pub "H2") := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [D_1])
  simp only [D_1, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σq, hsq, k, hk, hq, hf, -⟩ := setup_fact hes ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  match k, hk with
  | 2, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_D0.injEq] at hf
    exact .inl ⟨hf.1, (tuple4_inj hf.2).1⟩
  | 3, _ =>
    simp only [Setup, List.getElem_cons_succ, List.getElem_cons_zero, Fact.AgSt_D0.injEq] at hf
    exact .inr ⟨hf.1, (tuple4_inj hf.2).1⟩
  | 0, _ | 1, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [Setup] at hf

theorem outS_origin (hes : ReachableE rules es) {t : Nat} {A B x : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_S A B x)))) :
    (∃ pre σ hs, StepAt rules es pre H_1 σ hs ∧ A = σ.H ∧ B = σ.D ∧ x = σ.v) ∨
    (∃ pre σ hs, StepAt rules es pre D_1 σ hs ∧ A = σ.D ∧ B = σ.H ∧
      x = sg(encp(σ.v, (freshVec pre.length D_1.nFresh)[0], σ.pkS), σ.sskD)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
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

/-- The voter's state `AgSt_H2`: from an `H_2` step. -/
theorem h2_of (hes : ReachableE rules es) {t : Nat} {X d bb v b : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.AgSt_H2 X ⟪d, bb, v, b⟫)))) :
    ∃ (p2 : List (Entry Fact Action)) (σ2 : H_2.Vars) (hs2 : List Nat), StepAt rules es p2 H_2 σ2 hs2 ∧
      X = σ2.H ∧ b = σ2.b := by
  obtain ⟨q, σ, hsq, k, hk, hq, hf⟩ := only_rule_fact hes H_2 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  simp only [H_2, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_2, List.getElem_cons_zero, Fact.AgSt_H2.injEq] at hf
    exact ⟨q, σ, hsq, hq, hf.1, (tuple4_inj hf.2).2.2.2⟩

theorem h2_names (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : H_2.Vars} {hs : List Nat}
    (h : StepAt rules es pre H_2 σ hs) :
    (σ.H = pub "H1" ∧ σ.D = pub "D1") ∨ (σ.H = pub "H2" ∧ σ.D = pub "D2") := by
  obtain ⟨t, -, ht⟩ := prem_get h 0 (by simp [H_2])
  simp only [H_2, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨q, σ1, hsq, k, hk, hq, hf⟩ := only_rule_fact hes H_1 ht (by
    intro r hr hne σ fr hm
    rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hne rfl | simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm)
  simp only [H_1, List.length_cons, List.length_nil] at hk
  match k, hk with
  | 0, _ =>
    simp only [H_1, List.getElem_cons_zero, Fact.AgSt_H1.injEq] at hf
    rw [hf.1, (tuple3_inj hf.2).1]
    exact h1_names hes hq
  | 1, _ => simp [H_1] at hf

end Device

theorem indivVerif_v_proof : indivVerif_v := by
  rintro tr h hlin hR H v i b hb j bOther hbo ⟨hi, hj⟩
  obtain ⟨BB', b2, hb2, l, hrec⟩ := indivVerif_b_proof tr h hlin hR H b hb j bOther hbo hj
  obtain ⟨hos, -⟩ := hR
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hm; done)
  simp only [H_3, List.mem_singleton, Action.Verify.injEq] at hm
  obtain ⟨t0, -, ht0⟩ := prem_get hst 0 (by simp [H_3])
  simp only [H_3, List.getElem_cons_zero, Prem.fact] at ht0
  obtain ⟨p2, σ2, hs2, hst2, hH2, hb2'⟩ := h2_of hes ht0
  obtain ⟨u, -, hu⟩ := prem_get hst2 1 (by simp [H_2])
  simp only [H_2, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu
  obtain ⟨u', hu'⟩ := inS_outS hes hu
  obtain ⟨pd, σd, hsd, hqd, hA, hB, hbd⟩ : ∃ (pd : List (Entry Fact Action)) (σd : D_1.Vars) (hsd : List Nat),
      StepAt rules es pd D_1 σd hsd ∧ σ2.D = σd.D ∧ σ2.H = σd.H ∧
      σ2.b = sg(encp(σd.v, (freshVec pd.length D_1.nFresh)[0], σd.pkS), σd.sskD) := by
    rcases outS_origin hes hu' with ⟨p1, σ1, hs1, hq1, hA, -, -⟩ | h'
    · exfalso
      rcases h2_names hes hst2 with ⟨-, e⟩ | ⟨-, e⟩ <;> rcases h1_names hes hq1 with ⟨e', -⟩ | ⟨e', -⟩ <;>
        rw [e, e'] at hA <;> exact absurd (pub_eq_pub.1 hA) (by decide)
    · exact h'
  obtain ⟨w, -, hw⟩ := prem_get hqd 1 (by simp [D_1])
  simp only [D_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hw
  obtain ⟨w', hw'⟩ := inS_outS hes hw
  obtain ⟨p1, σ1, hs1, hq1, hA1, hv1⟩ : ∃ (p1 : List (Entry Fact Action)) (σ1 : H_1.Vars) (hs1 : List Nat),
      StepAt rules es p1 H_1 σ1 hs1 ∧ σd.H = σ1.H ∧ σd.v = σ1.v := by
    rcases outS_origin hes hw' with ⟨p1, σ1, hs1, hq1, hA1, -, hv1⟩ | ⟨pd', σd', hsd', hqd', hA', -, -⟩
    · exact ⟨p1, σ1, hs1, hq1, hA1, hv1⟩
    · exfalso
      rcases d1_names hes hqd with ⟨-, e⟩ | ⟨-, e⟩ <;> rcases d1_names hes hqd' with ⟨e', -⟩ | ⟨e', -⟩ <;>
        rw [e, e'] at hA' <;> exact absurd (pub_eq_pub.1 hA') (by decide)
  obtain ⟨pv, rv, σv, hsv, hstv, -, hmv⟩ := step_of hes hi
  rcases mem_rules hstv.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1, BB, A_1, H_3] at hmv; done)
  simp only [H_1, List.mem_cons, List.not_mem_nil, or_false, Action.Vote.injEq, reduceCtorEq, false_or] at hmv
  have hsame := h1_same hes hos hq1 hstv (by rw [← hA1, ← hB, ← hH2, ← hm.1, hmv.1])
  refine ⟨BB', b2, hb2, l, (freshVec pd.length D_1.nFresh)[0], σd.pkS, σd.sskD, hrec, ?_⟩
  rw [hm.2.1, hb2', hbd, hv1, hsame, ← hmv.2]

end alethea_vot_ShHh

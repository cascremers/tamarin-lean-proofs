import Distribution.examples.csf23_subterms.ParserTests.Theory
import Tamarin.Proofs.Formulas
import Tamarin.Proofs.Rules
import TamarinDyLean.Replay.Semantics

/- The reserved-name warning does not prevent Tamarin and Lean from agreeing
on these rules. Transport strict subterms to the normalised values, including
the numeric order on leaves and the AC sublist relation on multiset nodes. -/
open Tamarin.DSL Tamarin.Semantics TamarinDyLean
#tamarin_dylean ParserTests.deep as ParserTests.Model
namespace ParserTests.Model
open Tamarin DY
#tamarin_model_correspondence

private theorem ok : TamarinDyLean.SigOK theoryData.sig :=
  TamarinDyLean.SigOK.of_fragment bytes_disjoint confluent (TamarinDyLean.parts_of_report fragment).1

private abbrev v := vl theoryData.sig id

private theorem below {a b : M} (ha : a.Built theoryData.sig) (hb : b.Built theoryData.sig) :
    Subterm ParserTests.deep.sig a b ↔ StrictSubtermNAC (subtermACNames theoryData.sig) (v a) (v b) :=
  (ok.subterm (by decide +kernel) inj_id ha hb).symm

private theorem num {a : M} (ha : a.IsNat) : ∃ m, 1 ≤ m ∧ v a = natVal m :=
  isNat_iff.mp (isNat_vl (sig := theoryData.sig) rfl ha)

private theorem add (a b : M) :
    v (.app "%+" [a,b]) = natAdd (v a) (v b) := by
  simp only [v, vl_nat, Term.valN, List.map_cons, List.map_nil, appV_tplus (sig := theoryData.sig) rfl]

private theorem unit_val : v (.app "%1" []) = natVal 1 := by
  simp only [v, vl_nat, Term.valN, appV_natOne (sig := theoryData.sig) rfl, List.map_nil, natOne]

theorem nat_chain : SnatChain := by
  rw [SnatChain, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [SnatChain.deep]
  tamarin_sat
  rintro a ha b hb i j -
  obtain ⟨m, hm, em⟩ := num ha
  obtain ⟨n, hn, en⟩ := num hb
  rw [below (.nat a rfl ha) (.nat b rfl hb),
      below (.nat b rfl hb) (.nat _ rfl (.plus .one ha)), add, unit_val, em, en]
  rw [natAdd_natVal (by decide) hm]
  by_cases lt : m < n
  · exact .inl (.nat (natOf?_natVal hm) (natOf?_natVal hn) lt)
  · exact .inr (.nat (natOf?_natVal hn) (natOf?_natVal (by omega)) (by omega))

private theorem pair_node (a b : M) : v (.app "pair" [a,b]) = node "pair" [v a, v b] := by
  unfold v
  rw [vl_app ok.natsyms (f := "pair") (us := [a,b]) rfl, app_of_freeSym _ (by decide +kernel)]
  rfl

theorem pair_below : SnegRecurse := by
  rw [SnegRecurse, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [SnegRecurse.deep]
  tamarin_sat
  rintro a ha i -
  have ba : a.Built theoryData.sig := ha
  apply (below ba (.app "pair" [a,a] rfl (by simpa using ba))).mpr
  rw [pair_node]
  exact .arg (view_node _ _) (by simp)

private theorem num_lt {m n : Nat} (hm : 1 ≤ m)
    (h : StrictSubtermNAC (subtermACNames theoryData.sig) (natVal m) (natVal n)) : m < n := by
  have no : ∀ x, ¬ StrictSubtermAC (subtermACNames theoryData.sig) x (natVal n) := by
    intro x h'
    obtain ⟨_, _, he⟩ := h'.view
    rw [view_none_of_pub bytes_disjoint (isPub_natVal n)] at he
    contradiction
  rcases (strictSubtermNAC_iff bytes_disjoint).mp h with h' | ⟨i, j, he, lt, heq | h'⟩
  · exact (no _ h').elim
  · rw [natOf?_natVal hm] at he
    obtain rfl := Option.some.inj he
    rwa [natVal_inj heq]
  · exact (no _ h').elim

theorem nat_antisymm : antiCharlie := by
  rw [antiCharlie, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [antiCharlie.deep]
  tamarin_sat
  rintro a ha b hb i j - h
  obtain ⟨m, hm, em⟩ := num ha
  obtain ⟨n, hn, en⟩ := num hb
  rw [below (.nat a rfl ha) (.nat _ rfl (.plus hb .one)),
      below (.nat b rfl hb) (.nat _ rfl (.plus ha .one)), add, add, unit_val, em, en,
      natAdd_natVal hn (by decide), natAdd_natVal hm (by decide)] at h
  have h₁ := num_lt hm h.1
  have h₂ := num_lt hn h.2.1
  apply h.2.2
  apply Msg.cls_eq_iff.mp
  apply (vl_eq_iff ok inj_id (.nat a rfl ha) (.nat b rfl hb)).mp
  have mn : m = n := by omega
  exact em.trans ((congrArg natVal mn).trans en.symm)

theorem pair_chain : Sneg := by
  rw [Sneg, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [Sneg.deep]
  tamarin_sat
  rintro a ha b hb i j -
  have ba : a.Built theoryData.sig := ha
  have bb : b.Built theoryData.sig := hb
  have bp : Msg.Built theoryData.sig (.app "pair" [a,a] : M) :=
    .app _ _ rfl (by simpa using ba)
  rw [below bp bb, below ba bb]
  by_cases h : StrictSubtermNAC (subtermACNames theoryData.sig) (v (.app "pair" [a,a])) (v b)
  · right
    refine .trans ?_ h
    rw [pair_node]
    exact .arg (view_node _ _) (by simp)
  · exact .inl h

private theorem below_hash {x y : Bytes} {acs : List String}
    (h : StrictSubtermNAC acs x (node "h" [y])) : x = y ∨ StrictSubtermNAC acs x y := by
  generalize he : node "h" [y] = z at h
  induction h with
  | arg hv hm =>
    rw [← he, view_node] at hv
    cases hv
    exact .inl (List.mem_singleton.mp hm)
  | sum _ hv hl ht _ =>
    rw [← he, view_node] at hv
    cases hv
    simp only [List.length_cons, List.length_nil] at ht
    omega
  | @nat _ _ _ n _ hn _ =>
    obtain ⟨_, eq⟩ := TamarinDyLean.eq_natVal_of_natOf? hn
    have e := view_none_of_pub bytes_disjoint (isPub_natVal n)
    rw [← eq, ← he, view_node] at e
    contradiction
  | trans h₁ _ _ ih =>
    right
    rcases ih he with rfl | h₂
    · exact h₁
    · exact .trans h₁ h₂

theorem hash_below : arityOneDeduction := by
  rw [arityOneDeduction, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [arityOneDeduction.deep]
  tamarin_sat
  rintro a ha b hb i j - ⟨hn, sub, ne⟩
  have ba : a.Built theoryData.sig := ha
  have bb : b.Built theoryData.sig := hb
  have bh : Msg.Built theoryData.sig (.app "h" [b] : M) :=
    .app _ _ rfl (by simpa using bb)
  rw [below ba bh] at sub
  unfold v at sub
  rw [vl_app ok.natsyms (f := "h") (us := [b]) rfl, app_of_freeSym _ (by decide +kernel)] at sub
  rcases below_hash sub with eq | h
  · exact ne (Msg.cls_eq_iff.mp ((vl_eq_iff ok inj_id ba bb).mp eq))
  · exact hn ((below ba bb).mpr h)

/- Count application nodes and argument slots. AC sublists shrink this
measure strictly. Numeric comparisons between literal leaves are separate. -/
private def rankStep : Bytes.Function Nat := fun x rec =>
  match hx : ALaCarte.SubFunctorTC.proj (f := AppF) x with
  | none => 0
  | some f => 1 + f.args.length + (f.args.attach.map fun y => rec y.1 (dh_sizeOf_arg hx y.2)).sum

private def rankApp : Bytes.Function.Part AppF Nat := fun f rec =>
  rankStep (ALaCarte.SubFunctorTC.inj f) fun y h =>
    rec y (by rw [ALaCarte.SubFunctorTC.sizeOf_commutes] at h; exact h)

private instance : Bytes.Function.Has rankApp rankStep where
  toALaCarte := by with_unfolding_all exact ⟨fun _ _ => rfl⟩

private def rank (b : Bytes) := b.rec rankStep

private theorem rank_node (f : String) (xs : List Bytes) :
    rank (node f xs) = 1 + xs.length + (xs.map rank).sum := by
  unfold rank node
  rw [Bytes.rec_pack rankApp rankStep]
  simp only [rankApp, rankStep]
  split
  · rename_i hx
    rw [ALaCarte.SubFunctorTC.proj_inj_eq] at hx
    cases hx
  · rename_i hx
    rw [ALaCarte.SubFunctorTC.proj_inj_eq] at hx
    cases hx
    simp

private theorem sum_bound {l r : List Nat} (h : l.Sublist r) : l.sum ≤ r.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

private theorem rank_sub {x y : Bytes} {acs : List String} (h : StrictSubtermAC acs x y) :
    rank x < rank y := by
  induction h with
  | arg hv hm =>
    rw [eq_node_of_view' hv, rank_node]
    simp only
    have := sum_bound ((List.singleton_sublist.mpr hm).map rank)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at this
    omega
  | sum _ hv hl ht hs =>
    rw [eq_node_of_view' hv, rank_node, rank_node]
    simp only
    have := sum_bound (hs.map rank)
    omega
  | trans _ _ h₁ h₂ => exact Nat.lt_trans h₁ h₂

private theorem irrefl {x : Bytes} {acs : List String} (h : StrictSubtermNAC acs x x) : False := by
  rcases (strictSubtermNAC_iff bytes_disjoint).mp h with h' | ⟨i, j, he, lt, heq | h'⟩
  · exact (Nat.lt_irrefl _) (rank_sub h')
  · rw [heq, natOf?_natVal (by omega)] at he
    cases he
    omega
  · obtain ⟨_, eq⟩ := TamarinDyLean.eq_natVal_of_natOf? he
    obtain ⟨_, _, hv⟩ := h'.view
    rw [eq, view_none_of_pub bytes_disjoint (isPub_natVal i)] at hv
    contradiction

theorem self_subterm : testEqual := by
  rw [testEqual, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [testEqual.deep]
  tamarin_sat
  rintro a ha i - h
  exact irrefl ((below ha ha).mp h)

theorem no_cycle : Schain := by
  rw [Schain, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [Schain.deep]
  tamarin_sat
  rintro a ha b hb i j - ⟨h₁,h₂⟩
  have ba : a.Built theoryData.sig := ha
  have bp : Msg.Built theoryData.sig (.app "pair" [a,a] : M) :=
    .app _ _ rfl (by simpa using ba)
  have h := StrictSubtermNAC.trans ((below bp hb).mp h₁) ((below hb ba).mp h₂)
  rw [pair_node] at h
  exact irrefl (h.trans (.arg (view_node _ _) (by simp)))

theorem no_larger_pair : SRecurse := by
  rw [SRecurse, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [SRecurse.deep]
  tamarin_sat
  rintro a ha i - h
  have ba : a.Built theoryData.sig := ha
  have bp : Msg.Built theoryData.sig (.app "pair" [a,a] : M) :=
    .app _ _ rfl (by simpa using ba)
  have bt : Msg.Built theoryData.sig (.app "pair" [a,.app "pair" [a,a]] : M) :=
    .app _ _ rfl (by simp [ba, bp])
  have sub := (below bt bp).mp h
  rw [pair_node, pair_node] at sub
  exact irrefl (sub.trans (.arg (view_node _ _) (by simp)))

private theorem no_below_pub (p : PV) {x : Bytes} :
    ¬ StrictSubtermNAC (subtermACNames theoryData.sig) x (pvOf theoryData.sig p) := by
  intro sub
  have hp := isPubOf_pvOf theoryData.sig p
  change isPubName (pvOf theoryData.sig p) = true at hp
  simp only [isPubName, Bool.and_eq_true] at hp
  have no : ∀ y, ¬ StrictSubtermAC (subtermACNames theoryData.sig) y (pvOf theoryData.sig p) := by
    intro y h
    obtain ⟨_, _, hv⟩ := h.view
    rw [view_none_of_pub bytes_disjoint hp.1] at hv
    contradiction
  rcases (strictSubtermNAC_iff bytes_disjoint).mp sub with h | ⟨m,n,_,lt,eq | h⟩
  · exact no _ h
  · have := hp.2
    rw [eq] at this
    simp [isNat, natOf?_natVal (show 1 ≤ n by omega)] at this
  · exact no _ h

theorem public_atom : Sinvalid := by
  rw [Sinvalid, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [Sinvalid.deep]
  tamarin_sat
  rintro a ha b hb i j ⟨⟨k,g,S',_,hk,hf⟩, -⟩ h
  have hg := Theory.isGroundInstance_of_action (hr.step_at hk).2.1 hf (by simp)
  have rules : ParserTests.deep.rules = [Create.deep, Inc.deep, AttackerMsg.deep, AttackerPub.deep, AttackerNat.deep, InOut.deep] := rfl
  simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
  rcases hg with ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, hσ, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
  all_goals simp [Rule.inst, Fact.inst, Create.deep, Inc.deep, AttackerMsg.deep, AttackerPub.deep,
    AttackerNat.deep, InOut.deep, Term.inst_var] at hf
  obtain ⟨p, hp⟩ := hσ ⟨"x", .pub⟩
  rw [hp] at hf
  have eq := (vl_eq_iff ok inj_id (a := a) (b := .pub p) ha (.pub _)).mpr hf
  rw [vl_pub] at eq
  have sub := (below hb ha).mp h
  unfold v at sub
  rw [eq] at sub
  exact no_below_pub p sub

/- A normalised multiset is either a single element or a sorted union.
Adding another nonempty multiset preserves its arguments as a proper sublist. -/
private theorem frag : SigFragment theoryData.sig.noNat :=
  ⟨bytes_disjoint, rfl, rootStable_of_sc_or_check (by decide +kernel), confluent,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem shape {a : M} (ha : a.Built theoryData.sig) :
    unionArgs (v a) = [v a] ∨ ∃ xs, v a = node "union" xs ∧ 2 ≤ xs.length ∧
      xs.Pairwise (fun a b => ule a b = true) := by
  obtain ⟨m, hm, -, he, -, binary⟩ :=
    exists_canon_val_all bytes_disjoint.embedding frag.norm (numOut a)
  have bin := (binary (frag.sumBinary (numOut_built rfl ok.natsyms ha))).1
  have eq : v a = m.embedS theoryData.sig.noNat.flat fv pv := by
    rw [v, vl_numOut rfl ok.natsyms ha, vl_noNat]
    rw [val_noNat] at he
    exact he
  rw [eq]
  have hS := frag.norm.syms
  cases hm with
  | fresh n => left; simp [Term.embedS, unionArgs, bytes_disjoint.embedding.fv_app]
  | pub p => left; simp [Term.embedS, unionArgs, bytes_disjoint.embedding.pv_app]
  | app f args hf _ =>
    have ne : f ≠ "union" := by intro hf'; subst f; contradiction
    left
    simp [Term.embedS, unionArgs, hf, ne, view_node]
  | sum sym xs hs h1 h2 _ hel order =>
    rw [embedS_nest_node bytes_disjoint.embedding hS hs hel h1 h2]
    by_cases h : sym.name = "union"
    · have eqs : sym = unionSym := by
        change sym ∈ [_, _, _] at hs
        simp at hs
        rcases hs with rfl | rfl | rfl <;> first | rfl | contradiction
      subst sym
      right
      refine ⟨_, rfl, ?_, order⟩
      rw [List.length_map]
      have hne := bin.nestElems_ne_nil hs rfl
      cases xs with
      | nil => exact (hne rfl).elim
      | cons => simp only [List.length_cons] at h1 ⊢; omega
    · left; simp [unionArgs, view_node, h]

private theorem args_pos {a : M} (ha : a.Built theoryData.sig) : 1 ≤ (unionArgs (v a)).length := by
  rcases shape ha with eq | ⟨xs, eq, h, _⟩
  · rw [eq]; exact Nat.le_refl _
  · rw [eq]; simp [unionArgs, view_node]; omega

private theorem extend {a b : M} (ha : a.Built theoryData.sig) (hb : b.Built theoryData.sig) :
    StrictSubtermNAC (subtermACNames theoryData.sig) (v a) (v (.app "union" [a,b])) := by
  let xs := unionArgs (v a)
  let ys := unionArgs (v b)
  let zs := (xs ++ ys).mergeSort ule
  have perm : zs.Perm (xs ++ ys) := List.mergeSort_perm _ _
  have ordered : zs.Pairwise (fun a b => ule a b = true) := unionSym.norm_ordered (xs ++ ys)
  have length : zs.length = xs.length + ys.length := by rw [perm.length_eq, List.length_append]
  have hx : 1 ≤ xs.length := args_pos ha
  have hy : 1 ≤ ys.length := args_pos hb
  have eq : v (.app "union" [a,b]) = node "union" zs := by
    unfold v
    rw [vl_app ok.natsyms (f := "union") (us := [a,b]) rfl]
    change mkUnion [v a, v b] = _
    unfold mkUnion
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen : 2 ≤ zs.length := by omega
    split
    · rename_i e
      change zs = [_] at e
      rw [e] at hlen
      simp at hlen
    · rfl
  rw [eq]
  rcases shape ha with h | ⟨l, h, hlen, hl⟩
  · apply StrictSubtermNAC.arg (view_node _ _)
    apply perm.mem_iff.mpr
    simp [xs, h]
  · have eqx : xs = l := by simp [xs, h, unionArgs, view_node]
    subst l
    rw [h]
    exact .sum (by decide +kernel) (view_node _ _) hlen (by omega)
      (sublist_of_sorted_perm ordered hl perm)

private theorem bag {a b : M} (ha : a.Built theoryData.sig) (hb : b.Built theoryData.sig) :
    Msg.Built theoryData.sig (.app "union" [a,b] : M) :=
  .app _ _ rfl (by simp [ha, hb])

theorem bag_below : SnegACRecurse := by
  rw [SnegACRecurse, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [SnegACRecurse.deep]
  tamarin_sat
  rintro a ha i -
  exact (below ha (bag ha ha)).mpr (extend ha ha)

theorem no_larger_bag : SACRecurse := by
  rw [SACRecurse, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr hadm θ hθ
  simp only [SACRecurse.deep]
  tamarin_sat
  rintro a ha i - h
  have two := bag (a := a) (b := a) ha ha
  have sub := (below (bag two ha) two).mp h
  exact irrefl (sub.trans (extend two ha))

end ParserTests.Model

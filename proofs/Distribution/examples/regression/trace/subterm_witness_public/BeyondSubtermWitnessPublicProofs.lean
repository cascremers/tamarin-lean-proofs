/-
  Beyond Tamarin (improvement item 20, D269): the six lemmas of
  `examples/regression/trace/subterm-witness-public.spthy` that Tamarin cannot decide: its search
  stops with "analysis cannot be finished" (`results/replay.tsv` status `incomplete`), because a
  residual subterm constraint `s << x` stays unresolved (a regression test of Tamarin's subterm
  witnesses). Proven here without hypotheses (D70), with the helpers of
  `MiscSubtermWitnessPublicProofs`; listed in the historical `beyond.tsv` inventory (coverage counts the lemmas that
  Tamarin decides, D80).

  * **Three witnesses**, built by hand as in `MiscSubtermWitnessPublicProofs`: the attacker sends
    `h('c')` and `h(h('c'))`, which `RecvTwo` receives (`dependent_containers`: `'c' << x` and
    `x << y`); `Tagged(h('c'))` (`disequality`: `h('c')` is no pair `<'c', y>`, so the restriction
    `tagged` holds); `Excluded(h('d'))` (`negative_constraint`: `'c'` is no subterm of `h('d')`,
    so the restriction `excluded` holds). Tamarin's comment calls the last two true, "but the
    witness is not attempted".
  * **Three refutations** (`¬ L`): every application in a message that the attacker knows is a
    pair `<a, b>` or a hash `h(a)` (`PH`, by DyLean's least fixpoint as for `NoAbs`): it applies
    only public symbols, a destructor only where an equation rewrites (so `absent` never, and
    `fst`, `snd` give a component of a pair), and `p` is private; the rules output nothing, so the
    network carries only the attacker's own fresh values. So a received `x` has no strict subterm
    `p('c')` (`private_symbol`) or `absent('c')` (`destructor_symbol`), and a received `x` with a
    strict subterm is a pair or a hash, which the restrictions `shaped_pair` and `shaped_hash`
    exclude for `Shaped(x)` (`guard_shape`, which Tamarin's comment calls false).
-/
import Distribution.examples.regression.trace.subterm_witness_public.Theory
import Distribution.examples.regression.trace.subterm_witness_public.MiscSubtermWitnessPublicProofs

open DY Tamarin
open Tamarin.Notation

namespace SubtermWitnessPublic

/-! ## Terms -/

theorem ep (xs : List Bytes) : app sig "p" xs = node "p" xs :=
  app_node builtin_only rfl (by decide)

/-- A literal such as `'c'` has no strict subterms. -/
theorem not_strictSubterm_pub {x : Bytes} (s : String) : ¬ StrictSubterm x (pub s) := fun h => by
  obtain ⟨v, hv⟩ := strictSubterm_app h
  rw [pub, bytes_disjoint.app_lit] at hv
  cases hv

/-- `'c'` is no strict subterm of `h('d')`. -/
theorem c_not_sub_hd : ¬ StrictSubterm (pub "c") h(pub "d") := fun hs => by
  rw [eh] at hs
  obtain ⟨a, ha, he | hs'⟩ := strictSubterm_node hs (node_view "h" [pub "d"]) (by decide)
  · simp only [List.mem_singleton] at ha
    subst ha
    exact absurd (pub_eq_pub.1 he) (by decide)
  · simp only [List.mem_singleton] at ha
    subst ha
    exact not_strictSubterm_pub _ hs'

/-! ## The witnesses -/

/-- The actions of the witnesses: no `Excluded` or `Shaped`, and `Tagged` only of `h('c')`. -/
def tagOk : LAction Action → Bool
  | .user (.Tagged x) => decide (x = h(pub "c"))
  | .user (.Shaped _) => false
  | .user (.Excluded x) => decide (x = h(pub "d"))
  | _ => true

/-- The restrictions hold on a trace whose actions pass `tagOk`. -/
theorem restr_of_tagOk (tr : ExecTrace) (h : (actionsOf (A := Action) tr).all (fun p => tagOk p.2) = true) :
    Restrictions tr := by
  have key : ∀ i a, ActionAt tr i a → tagOk a = true :=
    fun i a ha => List.all_eq_true.1 h (i, a) ((actionAt_iff _ _ _).1 ha)
  refine ⟨fun x i hi => ?_, fun x i hi => ?_, fun _ _ _ hi => absurd (key _ _ hi) (by simp [tagOk]),
    fun _ _ hi => absurd (key _ _ hi) (by simp [tagOk]), trivial⟩
  · have hx := key _ _ hi
    simp only [tagOk, decide_eq_true_eq] at hx
    subst hx
    rintro ⟨y, hy⟩
    simp only [Tamarin.tuple, eh, epair] at hy
    exact absurd (node_inj hy).1 (by decide)
  · have hx := key _ _ hi
    simp only [tagOk, decide_eq_true_eq] at hx
    subst hx
    exact c_not_sub_hd

namespace DependentContainers

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "h" [.pub "c"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "h" [.pub "c"]) _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.app "h" [.app "h" [.pub "c"]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition :=
  reachable_step r1 i2 (Deriv.sound sig s1 (.app "h" [.app "h" [.pub "c"]]) _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ x := (.app "h" [.pub "c"] : GTerm).eval sig, y := (.app "h" [.app "h" [.pub "c"]] : GTerm).eval sig } : RecvTwo.Vars), [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3
  (⟨GTerm.isNormal_eval sig (.app "h" [.pub "c"]) (by native_decide),
    GTerm.isNormal_eval sig (.app "h" [.app "h" [.pub "c"]]) (by native_decide)⟩)

theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)
theorem restrictions : Restrictions s3 := restr_of_recvOnly s3 (by native_decide)

end DependentContainers

/-- **`dependent_containers`**: `RecvTwo(h('c'), h(h('c')))`, with `'c' << h('c') << h(h('c'))`. -/
theorem dependent_containers_proof : dependent_containers :=
  ⟨DependentContainers.s3, DependentContainers.r3, DependentContainers.linear,
    DependentContainers.restrictions, h(pub "c"), h(h(pub "c")), 4, (actionAt_iff _ _ _).2 (by native_decide),
    sub_h _, sub_h _⟩

namespace Disequality

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "h" [.pub "c"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "h" [.pub "c"]) _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ x := (.app "h" [.pub "c"] : GTerm).eval sig } : Tagged.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig (.app "h" [.pub "c"]) (by native_decide))

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)
theorem restrictions : Restrictions s2 := restr_of_tagOk s2 (by native_decide)

end Disequality

/-- **`disequality`**: `Tagged(h('c'))`; `h('c')` is no pair `<'c', y>`. -/
theorem disequality_proof : disequality :=
  ⟨Disequality.s2, Disequality.r2, Disequality.linear, Disequality.restrictions,
    h(pub "c"), 2, (actionAt_iff _ _ _).2 (by native_decide), sub_h _⟩

namespace NegativeConstraint

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "h" [.pub "d"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "h" [.pub "d"]) _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨4, by decide⟩, (({ x := (.app "h" [.pub "d"] : GTerm).eval sig } : Excluded.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig (.app "h" [.pub "d"]) (by native_decide))

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)
theorem restrictions : Restrictions s2 := restr_of_tagOk s2 (by native_decide)

end NegativeConstraint

/-- **`negative_constraint`**: `Excluded(h('d'))`; `'c'` is no subterm of `h('d')`. -/
theorem negative_constraint_proof : negative_constraint :=
  ⟨NegativeConstraint.s2, NegativeConstraint.r2, NegativeConstraint.linear, NegativeConstraint.restrictions,
    h(pub "d"), 2, (actionAt_iff _ _ _).2 (by native_decide), sub_h _⟩

/-! ## The refutations: the attacker's messages are built from pairs and hashes -/

/-- An application the attacker can build: a pair or a hash. -/
def OkNode (f : String) (args : List Bytes) : Prop := (f = "pair" ∧ args.length = 2) ∨ (f = "h" ∧ args.length = 1)

/-- Every application in `b`, at its root or below, is a pair or a hash. -/
def PH (b : Bytes) : Prop := ∀ f args, (b = node f args ∨ StrictSubterm (node f args) b) → OkNode f args

theorem ph_atom {b : Bytes} (hb : b.view? AppF = none) : PH b := by
  rintro f args (h | h)
  · rw [h, node_view] at hb; cases hb
  · obtain ⟨v, hv⟩ := strictSubterm_app h
    rw [hb] at hv; cases hv

theorem ph_node {f : String} {args : List Bytes} (hok : OkNode f args) (h : ∀ a ∈ args, PH a) :
    PH (node f args) := by
  have hu : f ≠ "union" := by rcases hok with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  rintro f' args' (he | hs)
  · obtain ⟨rfl, rfl⟩ := node_inj he
    exact hok
  · obtain ⟨a, ha, he | hs'⟩ := strictSubterm_node hs (node_view f args) hu
    · exact h a ha f' args' (.inl he.symm)
    · exact h a ha f' args' (.inr hs')

theorem ph_arg {f : String} {args : List Bytes} (h : PH (node f args)) {a : Bytes} (ha : a ∈ args) : PH a := by
  have hs : StrictSubterm a (node f args) := .arg (node_view f args) ha
  rintro f' args' (he | hs')
  · exact h f' args' (.inr (he ▸ hs))
  · exact h f' args' (.inr (.trans hs' hs))

/-- The attacker cannot apply the private `p`. -/
theorem not_canApply_p (args : List Bytes) : sig.canApply "p" args = false := by
  have e : sig.funs = [⟨"pair", 2, false⟩, ⟨"fst", 1, false⟩, ⟨"snd", 1, false⟩, ⟨"h", 1, false⟩,
      ⟨"p", 1, true⟩, ⟨"absent", 1, false⟩] := by with_unfolding_all rfl
  simp [Semantics.Signature.canApply, Semantics.Signature.isPublic, e]

/-- The symbols that are destructors of the theory (`dest-pairing`, `absent`). -/
theorem sig_destructors : sig.destructors = ["fst", "snd", "absent"] := by with_unfolding_all rfl

/-- The arity of an applicable public symbol. -/
theorem arity_of_canApply {f : String} {args : List Bytes} (h : sig.canApply f args = true) :
    (f = "pair" ∧ args.length = 2) ∨ (f = "h" ∧ args.length = 1) ∨ f = "fst" ∨ f = "snd" ∨ f = "absent" := by
  have hp := Semantics.Signature.isPublic_of_canApply h
  have e : sig.funs = [⟨"pair", 2, false⟩, ⟨"fst", 1, false⟩, ⟨"snd", 1, false⟩, ⟨"h", 1, false⟩,
      ⟨"p", 1, true⟩, ⟨"absent", 1, false⟩] := by with_unfolding_all rfl
  simp only [Semantics.Signature.isPublic, e, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
  rcases hp with ⟨⟨rfl, h2⟩, -⟩ | ⟨⟨rfl, -⟩, -⟩ | ⟨⟨rfl, -⟩, -⟩ | ⟨⟨rfl, h1⟩, -⟩ | ⟨-, h⟩ | ⟨⟨rfl, -⟩, -⟩
  · exact .inl ⟨rfl, h2.symm⟩
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inl ⟨rfl, h1.symm⟩)
  · cases h
  · exact .inr (.inr (.inr (.inr rfl)))

/-- **An application by the attacker keeps `PH`**: a pair or a hash of such messages, or a
    component of a pair (`fst`, `snd`); `absent` and `p` cannot be applied. -/
theorem ph_app {f : String} {args : List Bytes} (hc : sig.canApply f args = true)
    (h : ∀ a ∈ args, PH a) : PH (Tamarin.app sig f args) := by
  unfold Tamarin.app
  simp only [sig_multiset, sig_dh, sig_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none =>
    have hred : sig.reduces f args = false := by simp [Semantics.Signature.reduces, hfs]
    have hnd : sig.destructors.contains f = false := by
      simp only [Semantics.Signature.canApply, hred, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact hc.2
    rw [sig_destructors] at hnd
    rcases arity_of_canApply hc with hok | hok | rfl | rfl | rfl
    · exact ph_node (.inl hok) h
    · exact ph_node (.inr hok) h
    all_goals simp at hnd
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases mem_sig_rules hr with rfl | rfl
    · obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inl rfl) hrw
      have hp := h _ (List.mem_singleton.2 rfl)
      rcases hb with rfl | rfl
      · exact ph_arg hp (by simp)
      · exact ph_arg hp (by simp)
    · obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inr rfl) hrw
      have hp := h _ (List.mem_singleton.2 rfl)
      rcases hb with rfl | rfl
      · exact ph_arg hp (by simp)
      · exact ph_arg hp (by simp)

/-- **The attacker's messages are built from pairs and hashes** (as `knows_noAbs`). -/
theorem knows_ph {pre : List (Entry Fact Action)} (hpre : ReachableE rules pre) {b : Bytes}
    (hk : b.AttackerKnows (build pre)) : PH b := by
  refine Bytes.AttackerKnows.induction PH b (build pre) (fun x hx => ?_) (fun x hx => ?_) hk
  · rcases whole_cases hx with ⟨l, rfl⟩ | happ
    · exact ph_atom (bytes_disjoint.app_lit l)
    · rcases happ with ⟨f, args, hc, rfl, hargs⟩ | ⟨hms, -⟩ | ⟨s, hs, -⟩
      · exact ph_app hc hargs
      · rw [sig_multiset] at hms; cases hms
      · simp [sig_ac] at hs
  · obtain ⟨i, hi⟩ := base_cases hx
    rw [at?_build_net trace_disjoint] at hi
    cases hn : pre[i]? with
    | none => rw [hn] at hi; cases hi
    | some e =>
      rw [hn] at hi
      cases e <;> simp only [Option.bind_some, Entry.net?, Option.map_some, Option.map_none, Option.some.injEq,
        reduceCtorEq] at hi
      rename_i m
      have hm : m = x := congrArg Network.TracePart.Exec.msg hi
      subst hm
      rcases net_origin hpre hn with ⟨pre', s, -, -, rfl⟩ | ⟨pre', r, σ, hs, o, ho, hst, -, -⟩
      · exact ph_atom (bytes_disjoint.app_rnd _ _)
      · exfalso
        rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Recv, RecvPub, RecvTwo, Tagged, Excluded, Shaped] at ho

/-- The message of a `Recv`, `Tagged`, `Excluded` or `Shaped` action is built from pairs and hashes:
    the rule received it, and the attacker sent it. -/
theorem received_ph {tr : ExecTrace} (hreach : tr.Reachable transition) {i : Nat} {x : Bytes}
    (hi : ActionAt tr i (LAction.user (Action.Recv x)) ∨ ActionAt tr i (LAction.user (Action.Shaped x))) :
    PH x := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hreach
  have key : ∀ a, (a = Action.Recv x ∨ a = Action.Shaped x) → ActionAt (build es) i (LAction.user a) → PH x := by
    intro a ha hia
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hia
    obtain ⟨pre, r, σ, hs, hstep, -, -, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ha with rfl | rfl <;>
      simp only [Recv, RecvPub, RecvTwo, Tagged, Excluded, Shaped, List.mem_singleton, reduceCtorEq,
        Action.Recv.injEq, Action.Shaped.injEq] at hact <;>
      · obtain ⟨u, -, hu, -⟩ := Tamarin.SapicR.prem0_linear hstep rfl
        obtain ⟨pre', -, -, hk, hpre'⟩ := in_origin hes hu
        rw [hact]
        exact knows_ph hpre' hk
  rcases hi with hi | hi
  · exact key _ (.inl rfl) hi
  · exact key _ (.inr rfl) hi

/-- **`private_symbol`** is false: no message the attacker sends has `p('c')` below. -/
theorem private_symbol_proof : ¬ private_symbol := by
  rintro ⟨tr, hreach, -, -, x, i, hi, hs⟩
  have h := received_ph hreach (.inl hi) "p" [pub "c"] (.inr (by rw [← ep]; exact hs))
  simp [OkNode] at h

/-- **`destructor_symbol`** is false: no message the attacker sends has `absent('c')` below. -/
theorem destructor_symbol_proof : ¬ destructor_symbol := by
  rintro ⟨tr, hreach, -, -, x, i, hi, hs⟩
  have h := received_ph hreach (.inl hi) "absent" [pub "c"] (.inr (by rw [← eabsent]; exact hs))
  simp [OkNode] at h

/-- **`guard_shape`** is false: a message the attacker sends with a strict subterm is a pair or a
    hash, and the restrictions exclude `Shaped` of both. -/
theorem guard_shape_proof : ¬ guard_shape := by
  rintro ⟨tr, hreach, -, ⟨-, -, hpair, hhash, -⟩, x, i, hi, hs⟩
  obtain ⟨⟨f, args⟩, hv⟩ := strictSubterm_app hs
  have hx := eq_node_of_view' hv
  simp only at hx
  have h := received_ph hreach (.inr hi) f args (.inl hx)
  rcases h with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · match args, hl with
    | [a, b], _ =>
      subst hx
      exact hpair a b i (by simp only [Tamarin.tuple, epair]; exact hi)
  · match args, hl with
    | [a], _ =>
      subst hx
      exact hhash a i (by rw [eh]; exact hi)

end SubtermWitnessPublic

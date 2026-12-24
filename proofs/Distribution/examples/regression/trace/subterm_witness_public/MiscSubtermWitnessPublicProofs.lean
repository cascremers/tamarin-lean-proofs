/-
  Design document §14 item 34, §16 (D70): eight lemmas of
  `examples/regression/trace/subterm-witness-public.spthy` (`dest-pairing` and a destructor
  `absent/1` without equations), without hypotheses.

  * **Seven witnesses** (`public_constant`, `public_variable`, `message_variable`,
    `public_constructor`, `shared_container`, `independent_containers`, and the counterexample of
    `public_constant_never`). Tamarin's traces leave the received message `x` free below a `<<`
    constraint, so the replay cannot use them (it reads a free variable as a fresh public name, which
    has no strict subterms). Here each trace is built by hand, with the containing message that
    Tamarin's completion describes: the attacker sends `h('c')` (`<'c', 'd'>`, `h(h('c'))`, …),
    which it builds from public names, and the rule `Recv` (`RecvPub`, `RecvTwo`) receives it. The
    actions are checked by `actionAt_iff` on the concrete trace, `<<` by `StrictSubterm.arg`.
  * **`destructor_containing_message`**, which Tamarin falsifies (no trace has
    `Recv(<absent('c'), 'd'>)`): the attacker never knows a message with an application of `absent`
    (`NoAbs`). Its knowledge is DyLean's least fixpoint (`Bytes.AttackerKnows.induction`):
    * the attacker's rules, as the theory combines them (`#combine`, unfolded as in
      `#tamarin_disjointness`): literals, no random values, and the theory's symbols through
      `Signature.canApply`. A destructor applies only where an equation rewrites at the root, and
      no equation has `absent` at its root, so the attacker never applies `absent`; `h` and `pair`
      build nodes, and `fst`, `snd` give a component of a pair, so they keep `NoAbs`;
    * its base knowledge, the messages on the network: the rules have no outputs, so these are the
      attacker's own fresh values (`net_origin`).
    `Recv`'s message is an `In` fact, which the attacker sent and so knew (`in_origin`).
-/
import Distribution.examples.regression.trace.subterm_witness_public.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Secrecy

open DY Tamarin
open Tamarin.Notation

namespace SubtermWitnessPublic

#tamarin_disjointness

/-! ## Terms -/

theorem sig_rules : sig.rules = Semantics.Signature.pairing.rules := by with_unfolding_all rfl

/-- The theory's equations are the builtin ones of pairs (`dest-pairing`). -/
theorem builtin_only : BuiltinOnly sig where
  rules := by rw [sig_rules]; exact BuiltinOnly.pairing.rules
  noDH := rfl

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs :=
  app_node builtin_only rfl (by decide)
theorem epair (xs : List Bytes) : app sig "pair" xs = node "pair" xs :=
  app_node builtin_only rfl (by decide)
theorem eabsent (xs : List Bytes) : app sig "absent" xs = node "absent" xs :=
  app_node builtin_only rfl (by decide)

/-- The equations: `fst(<x, y>) = x` and `snd(<x, y>) = y`. -/
theorem mem_sig_rules {r : Semantics.RRule} (h : r ∈ sig.rules) :
    r = ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩ := by
  have e : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩] := by with_unfolding_all rfl
  rw [e] at h
  simpa using h

/-- `x << h(x)`. -/
theorem sub_h (x : Bytes) : StrictSubterm x h(x) := .arg (by rw [eh]; exact node_view _ _) (by simp)

/-- `x << <x, y>` and `y << <x, y>`. -/
theorem sub_fst (x y : Bytes) : StrictSubterm x ⟪x, y⟫ :=
  .arg (by simp only [Tamarin.tuple]; rw [epair]; exact node_view _ _) (by simp)
theorem sub_snd (x y : Bytes) : StrictSubterm y ⟪x, y⟫ :=
  .arg (by simp only [Tamarin.tuple]; rw [epair]; exact node_view _ _) (by simp)

/-! ## The witnesses -/

/-- The actions of the rules without restrictions. -/
def recvOnly : LAction Action → Bool
  | .user (.Tagged _) | .user (.Excluded _) | .user (.Shaped _) => false
  | _ => true

/-- The restrictions hold on a trace without the actions `Tagged`, `Excluded` and `Shaped` (the
    restriction `excluded` has a `<<`, so the theory has no `Restrictions.of_eval`). -/
theorem restr_of_recvOnly (tr : ExecTrace) (h : (actionsOf (A := Action) tr).all (fun p => recvOnly p.2) = true) :
    Restrictions tr := by
  have key : ∀ i a, ActionAt tr i a → recvOnly a = true :=
    fun i a ha => List.all_eq_true.1 h (i, a) ((actionAt_iff _ _ _).1 ha)
  exact ⟨fun _ _ hi => absurd (key _ _ hi) (by simp [recvOnly]), fun _ _ hi => absurd (key _ _ hi) (by simp [recvOnly]),
    fun _ _ _ hi => absurd (key _ _ hi) (by simp [recvOnly]), fun _ _ hi => absurd (key _ _ hi) (by simp [recvOnly]),
    trivial⟩

namespace PublicConstant

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "h" [.pub "c"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "h" [.pub "c"]) _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ x := (.app "h" [.pub "c"] : GTerm).eval sig } : Recv.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig (.app "h" [.pub "c"]) (by native_decide))

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)
theorem restrictions : Restrictions s2 := restr_of_recvOnly s2 (by native_decide)

end PublicConstant

/-- **`public_constant`**: the attacker sends `h('c')`, which `Recv` receives. -/
theorem public_constant_proof : public_constant :=
  ⟨PublicConstant.s2, PublicConstant.r2, PublicConstant.linear, PublicConstant.restrictions,
    h(pub "c"), 2, (actionAt_iff _ _ _).2 (by native_decide), sub_h _⟩

/-- **`public_constant_never`** is false: the same trace receives `h('c')`, which contains `'c'`. -/
theorem public_constant_never_proof : ¬ public_constant_never := fun h =>
  h PublicConstant.s2 PublicConstant.r2 PublicConstant.linear PublicConstant.restrictions
    h(pub "c") 2 ((actionAt_iff _ _ _).2 (by native_decide)) (sub_h _)

namespace PublicVariable

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "h" [.pub "a"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "h" [.pub "a"]) _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.pub "a" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "a") _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.pub "a"] : GTerm).eval sig, a := (.pub "a" : GTerm).eval sig } : RecvPub.Vars), [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3
  (⟨GTerm.isNormal_eval sig (.app "h" [.pub "a"]) (by native_decide),
    (by native_decide : Tamarin.isPub ((.pub "a" : GTerm).eval sig) = true)⟩)

theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)
theorem restrictions : Restrictions s3 := restr_of_recvOnly s3 (by native_decide)

end PublicVariable

/-- **`public_variable`**: `RecvPub(h('a'), 'a')`. -/
theorem public_variable_proof : public_variable :=
  ⟨PublicVariable.s3, PublicVariable.r3, PublicVariable.linear, PublicVariable.restrictions,
    h(pub "a"), pub "a", 4, (actionAt_iff _ _ _).2 (by native_decide), sub_h _⟩

namespace MessageVariable

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "h" [.pub "y"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "h" [.pub "y"]) _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.pub "y" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "y") _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ x := (.app "h" [.pub "y"] : GTerm).eval sig, y := (.pub "y" : GTerm).eval sig } : RecvTwo.Vars), [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3
  (⟨GTerm.isNormal_eval sig (.app "h" [.pub "y"]) (by native_decide),
    GTerm.isNormal_eval sig (.pub "y") (by native_decide)⟩)

theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)
theorem restrictions : Restrictions s3 := restr_of_recvOnly s3 (by native_decide)

end MessageVariable

/-- **`message_variable`**: `RecvTwo(h('y'), 'y')`. -/
theorem message_variable_proof : message_variable :=
  ⟨MessageVariable.s3, MessageVariable.r3, MessageVariable.linear, MessageVariable.restrictions,
    h(pub "y"), pub "y", 4, (actionAt_iff _ _ _).2 (by native_decide), sub_h _⟩

namespace PublicConstructor

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "h" [.app "h" [.pub "c"]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition :=
  reachable_step r0 i1 (Deriv.sound sig s0 (.app "h" [.app "h" [.pub "c"]]) _ (by native_decide))
def i2 : transition.Input :=
  ⟨.rule ⟨0, by decide⟩, (({ x := (.app "h" [.app "h" [.pub "c"]] : GTerm).eval sig } : Recv.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition :=
  reachable_step r1 i2 (GTerm.isNormal_eval sig (.app "h" [.app "h" [.pub "c"]]) (by native_decide))

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)
theorem restrictions : Restrictions s2 := restr_of_recvOnly s2 (by native_decide)

end PublicConstructor

/-- **`public_constructor`**: `Recv(h(h('c')))`. -/
theorem public_constructor_proof : public_constructor :=
  ⟨PublicConstructor.s2, PublicConstructor.r2, PublicConstructor.linear, PublicConstructor.restrictions,
    h(h(pub "c")), 2, (actionAt_iff _ _ _).2 (by native_decide), sub_h _⟩

namespace SharedContainer

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "c", .pub "d"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition :=
  reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "c", .pub "d"]) _ (by native_decide))
def i2 : transition.Input :=
  ⟨.rule ⟨0, by decide⟩, (({ x := (.app "pair" [.pub "c", .pub "d"] : GTerm).eval sig } : Recv.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition :=
  reachable_step r1 i2 (GTerm.isNormal_eval sig (.app "pair" [.pub "c", .pub "d"]) (by native_decide))

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)
theorem restrictions : Restrictions s2 := restr_of_recvOnly s2 (by native_decide)

end SharedContainer

/-- **`shared_container`**: `Recv(<'c', 'd'>)`. -/
theorem shared_container_proof : shared_container :=
  ⟨SharedContainer.s2, SharedContainer.r2, SharedContainer.linear, SharedContainer.restrictions,
    ⟪pub "c", pub "d"⟫, 2, (actionAt_iff _ _ _).2 (by native_decide), sub_fst _ _, sub_snd _ _⟩

namespace IndependentContainers

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "h" [.pub "c"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "h" [.pub "c"]) _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.app "h" [.pub "d"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "h" [.pub "d"]) _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ x := (.app "h" [.pub "c"] : GTerm).eval sig, y := (.app "h" [.pub "d"] : GTerm).eval sig } : RecvTwo.Vars), [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3
  (⟨GTerm.isNormal_eval sig (.app "h" [.pub "c"]) (by native_decide),
    GTerm.isNormal_eval sig (.app "h" [.pub "d"]) (by native_decide)⟩)

theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)
theorem restrictions : Restrictions s3 := restr_of_recvOnly s3 (by native_decide)

end IndependentContainers

/-- **`independent_containers`**: `RecvTwo(h('c'), h('d'))`. -/
theorem independent_containers_proof : independent_containers :=
  ⟨IndependentContainers.s3, IndependentContainers.r3, IndependentContainers.linear,
    IndependentContainers.restrictions, h(pub "c"), h(pub "d"), 4, (actionAt_iff _ _ _).2 (by native_decide),
    sub_h _, sub_h _⟩

/-! ## `destructor_containing_message`: the attacker never builds `absent(…)` -/

/-- `b` has no application of `absent`, at its root or below. -/
def NoAbs (b : Bytes) : Prop := ∀ args, b ≠ node "absent" args ∧ ¬ StrictSubterm (node "absent" args) b

/-- A strict subterm lies below an application. -/
theorem strictSubterm_app {x y : Bytes} (h : StrictSubterm x y) : ∃ v, y.view? AppF = some v := by
  induction h with
  | arg hv _ => exact ⟨_, hv⟩
  | union hv _ _ _ => exact ⟨_, hv⟩
  | trans _ _ _ ih2 => exact ih2

/-- The strict subterms of a node other than a union: its arguments and their strict subterms. -/
theorem strictSubterm_node {y z : Bytes} (h : StrictSubterm y z) :
    ∀ {f : String} {args : List Bytes}, z.view? AppF = some ⟨f, args⟩ → f ≠ "union" →
      ∃ a ∈ args, y = a ∨ StrictSubterm y a := by
  induction h with
  | arg hv hx =>
    intro f args hz _
    rw [hv] at hz
    simp only [Option.some.injEq, AppF.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨_, hx, .inl rfl⟩
  | union hv _ _ _ =>
    intro f args hz hf
    rw [hv] at hz
    simp only [Option.some.injEq, AppF.mk.injEq] at hz
    exact (hf hz.1.symm).elim
  | trans h1 _ _ ih2 =>
    intro f args hz hf
    obtain ⟨a, ha, h | h⟩ := ih2 hz hf
    · subst h; exact ⟨_, ha, .inr h1⟩
    · exact ⟨a, ha, .inr (.trans h1 h)⟩

/-- A value that is no application (a name, a fresh value) has no `absent`. -/
theorem noAbs_atom {b : Bytes} (hb : b.view? AppF = none) : NoAbs b := by
  intro args
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, node_view] at hb; cases hb
  · obtain ⟨v, hv⟩ := strictSubterm_app h
    rw [hb] at hv; cases hv

/-- A node other than `absent` and `union` whose arguments have no `absent`. -/
theorem noAbs_node {f : String} {args : List Bytes} (hf : f ≠ "absent") (hu : f ≠ "union")
    (h : ∀ a ∈ args, NoAbs a) : NoAbs (node f args) := by
  intro args'
  refine ⟨fun he => hf (node_inj he).1, fun hs => ?_⟩
  obtain ⟨a, ha, he | hs'⟩ := strictSubterm_node hs (node_view f args) hu
  · exact (h a ha args').1 he.symm
  · exact (h a ha args').2 hs'

/-- An argument of a node without `absent` has none. -/
theorem noAbs_arg {f : String} {args : List Bytes} (h : NoAbs (node f args)) {a : Bytes} (ha : a ∈ args) :
    NoAbs a := by
  intro args'
  have hs : StrictSubterm a (node f args) := .arg (node_view f args) ha
  refine ⟨fun he => (h args').2 (he ▸ hs), fun hs' => (h args').2 (.trans hs' hs)⟩

/-- The attacker cannot apply `absent`: a destructor applies only where an equation rewrites it,
    and the theory's equations are those of `fst` and `snd`. -/
theorem not_canApply_absent (args : List Bytes) : sig.canApply "absent" args = false := by
  have hr : sig.reduces "absent" args = false := by
    simp only [Semantics.Signature.reduces, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    apply List.findSome?_eq_none_iff.2
    intro r hr
    cases hrw : r.rewrite? "absent" args with
    | none => rfl
    | some b =>
      exfalso
      rcases mem_sig_rules hr with rfl | rfl <;>
        · have := rewrite_root rfl hrw; simp at this
  simp only [Semantics.Signature.canApply, hr, Bool.or_false, Bool.and_eq_false_iff, Bool.not_eq_false']
  exact .inr (by decide)

/-- The symbols the attacker may apply are the signature's. -/
theorem name_of_canApply {f : String} {args : List Bytes} (h : sig.canApply f args = true) :
    f ∈ ["pair", "fst", "snd", "h", "p", "absent"] := by
  have hp := Semantics.Signature.isPublic_of_canApply h
  unfold Semantics.Signature.isPublic at hp
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  have e : sig.funs.map (·.name) = ["pair", "fst", "snd", "h", "p", "absent"] := by with_unfolding_all rfl
  rw [← e, ← hsn.1.1]
  exact List.mem_map_of_mem hs

/-- **An application by the attacker has no `absent`** if its arguments have none: `h`, `pair`
    (and the private `p`) build nodes, `fst` and `snd` give a component of a pair, and `absent`
    cannot be applied. -/
theorem noAbs_app {f : String} {args : List Bytes} (hc : sig.canApply f args = true)
    (h : ∀ a ∈ args, NoAbs a) : NoAbs (Tamarin.app sig f args) := by
  have hf : f ≠ "absent" := by rintro rfl; rw [not_canApply_absent] at hc; cases hc
  have hu : f ≠ "union" := by
    have := name_of_canApply hc
    rintro rfl; simp at this
  unfold Tamarin.app
  simp only [sig_multiset, sig_dh, sig_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => exact noAbs_node hf hu h
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases mem_sig_rules hr with rfl | rfl
    · obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inl rfl) hrw
      have hp := h _ (List.mem_singleton.2 rfl)
      rcases hb with rfl | rfl
      · exact noAbs_arg hp (by simp)
      · exact noAbs_arg hp (by simp)
    · obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inr rfl) hrw
      have hp := h _ (List.mem_singleton.2 rfl)
      rcases hb with rfl | rfl
      · exact noAbs_arg hp (by simp)
      · exact noAbs_arg hp (by simp)

-- `whole_cases` and `base_cases` (D148), proven for this theory
#tamarin_attacker_cases

/-- **The attacker knows no message with `absent`**: the messages on the network are the attacker's
    fresh values (the rules have no outputs), and its rules keep `NoAbs`. -/
theorem knows_noAbs {pre : List (Entry Fact Action)} (hpre : ReachableE rules pre) {b : Bytes}
    (hk : b.AttackerKnows (build pre)) : NoAbs b := by
  refine Bytes.AttackerKnows.induction NoAbs b (build pre) (fun x hx => ?_) (fun x hx => ?_) hk
  · rcases whole_cases hx with ⟨l, rfl⟩ | happ
    · exact noAbs_atom (bytes_disjoint.app_lit l)
    · rcases happ with ⟨f, args, hc, rfl, hargs⟩ | ⟨hms, -⟩ | ⟨s, hs, -⟩
      · exact noAbs_app hc hargs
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
      · exact noAbs_atom (bytes_disjoint.app_rnd _ _)
      · exfalso
        rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Recv, RecvPub, RecvTwo, Tagged, Excluded, Shaped] at ho

/-- **`destructor_containing_message`** is false: `Recv`'s message was sent by the attacker, which
    never knows a message with `absent`. -/
theorem destructor_containing_message_proof : ¬ destructor_containing_message := by
  rintro ⟨tr, hreach, -, -, i, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hreach
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, -, -, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Recv, RecvPub, RecvTwo, Tagged, Excluded, Shaped, List.mem_singleton, reduceCtorEq,
      Action.Recv.injEq] at hact
  obtain ⟨u, -, hu, -⟩ := Tamarin.SapicR.prem0_linear hstep rfl
  obtain ⟨pre', -, -, hk, hpre'⟩ := in_origin hes hu
  have h := knows_noAbs hpre' hk
  rw [← hact] at h
  simp only [Tamarin.tuple, epair, eabsent] at h
  exact (noAbs_arg h (List.mem_cons_self ..) [pub "c"]).1 rfl

end SubtermWitnessPublic

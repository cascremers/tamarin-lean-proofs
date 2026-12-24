/-
  Design document §14, item 32 (natural numbers) and §16 (D70): all twelve lemmas of
  `examples/regression/trace/nat-subterm-sorts.spthy`, without hypotheses.
  * The five that Tamarin verifies: below a number there are only smaller numbers
    (`lt_of_strictSubtermN`), so a hash is never below a number (`hash_is_not_smaller`), no number
    is below itself (`typed_not_reflexive`), the numbers are totally ordered by `<<`
    (`typed_total_order`), and a value below or equal to a number would make `Restricted` log
    `A` of a number, which the restriction `no_nat` forbids (`restricted_subterm`,
    `restricted_equality`).
  * The six witnesses and the counterexample to `hash_is_smaller` are the replay's traces
    (design document §14, items 25 and 31). The replay cannot prove them: theories with numbers
    have no data for the model of §15 (D128), so the restriction and the formulas are proven
    here directly, the actions by `actionAt_iff` on the concrete trace.
-/
import Distribution.examples.regression.trace.nat_subterm_sorts.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace NatSubtermSorts

#tamarin_proof_traces

#tamarin_disjointness

theorem sig_known : KnownEqs sig := KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

theorem natOf?_node (f : String) (xs : List Bytes) : natOf? (node f xs) = none := by
  simp [natOf?, bytes_disjoint.lit_node]

/-- **Below a number there are only smaller numbers** (Tamarin's `S_nat` and `S_invalid`). -/
theorem lt_of_strictSubtermN {x y : Bytes} (h : StrictSubtermN x y) :
    isNat y = true → ∃ m n, natOf? x = some m ∧ natOf? y = some n ∧ m < n := by
  induction h with
  | arg hv _ =>
    intro hy
    obtain ⟨k, -, rfl⟩ := isNat_iff.1 hy
    rw [view_none_of_pub bytes_disjoint (isPub_natVal k)] at hv
    cases hv
  | union hv _ _ _ =>
    intro hy
    obtain ⟨k, -, rfl⟩ := isNat_iff.1 hy
    rw [view_none_of_pub bytes_disjoint (isPub_natVal k)] at hv
    cases hv
  | nat hx hy' hlt => exact fun _ => ⟨_, _, hx, hy', hlt⟩
  | trans _ _ ih1 ih2 =>
    intro hz
    obtain ⟨m, n, hm, hn, hmn⟩ := ih2 hz
    obtain ⟨k, m', hk, hm', hkm⟩ := ih1 (by simp [isNat, hm])
    rw [hm] at hm'
    cases hm'
    exact ⟨k, n, hk, hn, by omega⟩

theorem isNat_of_strictSubtermN {x y : Bytes} (h : StrictSubtermN x y) (hy : isNat y = true) :
    isNat x = true := by
  obtain ⟨m, -, hm, -, -⟩ := lt_of_strictSubtermN h hy
  simp [isNat, hm]

theorem not_strictSubtermN_self {x : Bytes} (hx : isNat x = true) : ¬ StrictSubtermN x x := fun h => by
  obtain ⟨m, n, hm, hn, hlt⟩ := lt_of_strictSubtermN h hx
  rw [hm] at hn
  cases hn
  omega

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs :=
  app_reserved sig_known rfl (by decide) (by decide)

/-- A hash is not a number. -/
theorem not_isNat_h (x : Bytes) : isNat h(x) = false := by
  simp [isNat, eh, natOf?_node]

theorem hash_arg {tr : ExecTrace} (h : tr.Reachable transition) {x n : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.Hash x n))) : x = h(pub "a") := by
  obtain ⟨r, σ, b, hr, -, ha, -⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl | rfl
  · simp only [Hash, List.mem_cons, List.not_mem_nil, or_false, Action.Hash.injEq] at ha
    exact ha.1
  · simp [Compare] at ha
  · simp [Restricted] at ha

theorem b_a {tr : ExecTrace} (h : tr.Reachable transition) {x n : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.B x n))) : ActionAt tr i (LAction.user (Action.A x)) := by
  obtain ⟨r, σ, b, hr, -, ha, hall⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl | rfl
  · simp [Hash] at ha
  · simp [Compare] at ha
  · simp only [Restricted, List.mem_cons, List.not_mem_nil, or_false, Action.B.injEq, reduceCtorEq,
      false_or] at ha
    obtain ⟨rfl, -⟩ := ha
    exact hall _ (by simp [Restricted])

/-! ## The lemmas that Tamarin verifies -/

theorem hash_is_not_smaller_proof : hash_is_not_smaller := by
  intro tr h _ _ x n hn i hi hsub
  rw [hash_arg h hi] at hsub
  have := isNat_of_strictSubtermN hsub hn
  rw [not_isNat_h] at this
  cases this

theorem typed_not_reflexive_proof : typed_not_reflexive :=
  fun _ _ _ _ _ hn _ _ => not_strictSubtermN_self hn

theorem typed_total_order_proof : typed_total_order := by
  intro _ _ _ _ m hm n hn _ _
  obtain ⟨a, ha, rfl⟩ := isNat_iff.1 hm
  obtain ⟨b, hb, rfl⟩ := isNat_iff.1 hn
  rcases Nat.lt_trichotomy a b with hab | rfl | hab
  · exact .inl (natVal_strictSubtermN ha hab)
  · exact .inr (.inr rfl)
  · exact .inr (.inl (natVal_strictSubtermN hb hab))

theorem restricted_subterm_proof : restricted_subterm := by
  intro tr h _ hres x n hn i hi hsub
  exact hres.1 x (isNat_of_strictSubtermN hsub hn) i (b_a h hi)

theorem restricted_equality_proof : restricted_equality := by
  intro tr h _ hres x n hn i hi heq
  exact hres.1 x (heq ▸ hn) i (b_a h hi)

/-! ## The replay's traces -/

/-- The restriction `no_nat` on a concrete trace, by evaluation. -/
theorem restrictions_of_check {tr : ExecTrace}
    (hc : (actionsOf (A := Action) tr).all (fun p => match p.2 with
      | .user (.A m) => !isNat m
      | _ => true) = true) : Restrictions tr := by
  refine ⟨fun m hm i hi => ?_, trivial⟩
  have := List.all_eq_true.1 hc _ ((actionAt_iff tr i _).1 hi)
  simp [hm] at this

namespace HashEventExists

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "'11" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "'11") _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ n := (.pub "'11" : GTerm).eval sig } : Hash.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 ((by native_decide : Tamarin.isNat ((.pub "'11" : GTerm).eval sig) = true))
theorem reachable : s2.Reachable transition := r2
theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

end HashEventExists

namespace HashIsSmaller

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "'11" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "'11") _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ n := (.pub "'11" : GTerm).eval sig } : Hash.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 ((by native_decide : Tamarin.isNat ((.pub "'11" : GTerm).eval sig) = true))
theorem reachable : s2.Reachable transition := r2
theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

end HashIsSmaller

namespace MixedPositiveExists

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "'111111111" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "'111111111") _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.pub "'111111111111" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "'111111111111") _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.pub "'111111111" : GTerm).eval sig, n := (.pub "'111111111111" : GTerm).eval sig } : Compare.Vars), [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨GTerm.isNormal_eval sig (.pub "'111111111") (by native_decide), (by native_decide : Tamarin.isNat ((.pub "'111111111111" : GTerm).eval sig) = true)⟩)
theorem reachable : s3.Reachable transition := r3
theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)

end MixedPositiveExists

namespace MixedNegativeExists

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "?x" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?x") _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.pub "'11" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "'11") _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.pub "?x" : GTerm).eval sig, n := (.pub "'11" : GTerm).eval sig } : Compare.Vars), [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), (by native_decide : Tamarin.isNat ((.pub "'11" : GTerm).eval sig) = true)⟩)
theorem reachable : s3.Reachable transition := r3
theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)

end MixedNegativeExists

namespace MixedNegativeEqualExists

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "'11" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "'11") _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.pub "'11" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "'11") _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.pub "'11" : GTerm).eval sig, n := (.pub "'11" : GTerm).eval sig } : Compare.Vars), [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨GTerm.isNormal_eval sig (.pub "'11") (by native_decide), (by native_decide : Tamarin.isNat ((.pub "'11" : GTerm).eval sig) = true)⟩)
theorem reachable : s3.Reachable transition := r3
theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)

end MixedNegativeEqualExists

namespace TypedSuccessorExists

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "'1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "'1") _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.pub "'11" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "'11") _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.pub "'1" : GTerm).eval sig, n := (.pub "'11" : GTerm).eval sig } : Compare.Vars), [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨GTerm.isNormal_eval sig (.pub "'1") (by native_decide), (by native_decide : Tamarin.isNat ((.pub "'11" : GTerm).eval sig) = true)⟩)
theorem reachable : s3.Reachable transition := r3
theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)

end TypedSuccessorExists

namespace RestrictedNonNatExists

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "a" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "a") _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.pub "'11" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "'11") _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ x := (.pub "a" : GTerm).eval sig, n := (.pub "'11" : GTerm).eval sig } : Restricted.Vars), [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨GTerm.isNormal_eval sig (.pub "a") (by native_decide), (by native_decide : Tamarin.isNat ((.pub "'11" : GTerm).eval sig) = true)⟩)
theorem reachable : s3.Reachable transition := r3
theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)

end RestrictedNonNatExists

theorem hash_event_exists_proof : hash_event_exists :=
  ⟨HashEventExists.s2, HashEventExists.reachable, HashEventExists.linear,
    restrictions_of_check (by native_decide), h(pub "a"), (.pub "'11" : GTerm).eval sig, by native_decide, 2,
    (actionAt_iff _ _ _).2 (by native_decide)⟩

/-- The counterexample: the hash  is not below the number 2. -/
theorem hash_is_smaller_refutation : ¬ hash_is_smaller := fun hl => by
  have hs := hl HashIsSmaller.s2 HashIsSmaller.reachable HashIsSmaller.linear
    (restrictions_of_check (by native_decide)) h(pub "a") ((.pub "'11" : GTerm).eval sig) (by native_decide) 2
    ((actionAt_iff _ _ _).2 (by native_decide))
  have := isNat_of_strictSubtermN hs (by native_decide)
  rw [not_isNat_h] at this
  cases this

theorem mixed_positive_exists_proof : mixed_positive_exists :=
  ⟨MixedPositiveExists.s3, MixedPositiveExists.reachable, MixedPositiveExists.linear,
    restrictions_of_check (by native_decide), (.pub "'111111111" : GTerm).eval sig,
    (.pub "'111111111111" : GTerm).eval sig, by native_decide, 4, (actionAt_iff _ _ _).2 (by native_decide),
    .nat (m := 9) (n := 12) (by native_decide) (by native_decide) (by decide)⟩

theorem mixed_negative_exists_proof : mixed_negative_exists :=
  ⟨MixedNegativeExists.s3, MixedNegativeExists.reachable, MixedNegativeExists.linear,
    restrictions_of_check (by native_decide), pub "?x", (.pub "'11" : GTerm).eval sig, by native_decide, 4,
    (actionAt_iff _ _ _).2 (by native_decide),
    fun hs => absurd (isNat_of_strictSubtermN hs (by native_decide)) (by native_decide)⟩

theorem mixed_negative_equal_exists_proof : mixed_negative_equal_exists :=
  ⟨MixedNegativeEqualExists.s3, MixedNegativeEqualExists.reachable, MixedNegativeEqualExists.linear,
    restrictions_of_check (by native_decide), (.pub "'11" : GTerm).eval sig, (.pub "'11" : GTerm).eval sig, by native_decide, 4,
    (actionAt_iff _ _ _).2 (by native_decide), rfl, not_strictSubtermN_self (by native_decide)⟩

theorem typed_successor_exists_proof : typed_successor_exists :=
  ⟨TypedSuccessorExists.s3, TypedSuccessorExists.reachable, TypedSuccessorExists.linear,
    restrictions_of_check (by native_decide), 4, (actionAt_iff _ _ _).2 (by native_decide),
    .nat (m := 1) (n := 2) (by native_decide) (by native_decide) (by decide)⟩

theorem restricted_non_nat_exists_proof : restricted_non_nat_exists :=
  ⟨RestrictedNonNatExists.s3, RestrictedNonNatExists.reachable, RestrictedNonNatExists.linear,
    restrictions_of_check (by native_decide), (.pub "'11" : GTerm).eval sig, by native_decide, 4,
    (actionAt_iff _ _ _).2 (by native_decide)⟩

end NatSubtermSorts

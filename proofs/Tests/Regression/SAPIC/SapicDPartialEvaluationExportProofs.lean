/-
  All ten lemmas of
  `examples/regression/trace/partial-evaluation-export.spthy` (natural numbers, an explicit
  variant with a destructor application, an embedded restriction), without hypotheses.
  * The three that Tamarin falsifies (no trace) are refuted (`¬ L`):
    - `unreduced_secret`: `Secret(m)` logs a fresh value; `Unreduced(m)` is logged only by the
      variant `Dec___VARIANT_1`, with `m = sdec(x, k)`, and that variant's guard says
      that `sdec(x, k)` does not reduce, so `m` is the application itself, not a fresh value;
    - `pruned_family_unreachable`: `Pruned()` needs `State('unseeded')`, and only
      `State('a')` and `State('b')` are ever stored (`origin_State`);
    - `embedded_restriction_second`: `NaturalUsed(%1 %+ %1)` comes with
      `Restr_NaturalUse_1(%1 %+ %1)`, whose restriction asks `2 << 2`.
  * The seven witnesses are the replay's traces (copied from `.corpus`). The replay cannot prove
    them: theories with numbers have no data for the DyLean model, so, as in
    `Distribution/examples/regression/trace/nat_subterm_sorts/Proofs.lean`, the restriction is proven here directly
    (`restrictions_of_check`) and the actions by `actionAt_iff` on the concrete trace.
-/
import Regression.SAPIC.SapicDPartialEvaluationExport
import Distribution.Shared.SAPIC.TraceLemmas

open DY Tamarin
open Tamarin.Notation

namespace PartialEvaluationExport

#tamarin_proof_traces

#tamarin_disjointness

open DY Tamarin in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
/-- **Where a stored `State` comes from**: the step of a rule that concludes it. The text of
    the theory's origin kit (`originKit`); `#tamarin_origin_kit` itself fails on this theory, in
    its lemma for `NaturalState`, whose numbers it spells `app sig "%1" []`. -/
theorem origin_State {es : List (Tamarin.Entry Fact Action)} (hes : Tamarin.ReachableE rules es) {u : Nat} {a0 : DY.Bytes}
    (hu : es[u]? = some (.st (.user (Fact.State a0)))) :
    (∃ (p : List (Tamarin.Entry Fact Action)) (σ : SeedA.Vars) (hs : List Nat),
      Tamarin.StepAt rules es p SeedA σ hs ∧ u = p.length + SeedA.nFresh + 1 + 0 ∧ (Tamarin.pub "a") = a0) ∨
    (∃ (p : List (Tamarin.Entry Fact Action)) (σ : SeedB.Vars) (hs : List Nat),
      Tamarin.StepAt rules es p SeedB σ hs ∧ u = p.length + SeedB.nFresh + 1 + 0 ∧ (Tamarin.pub "b") = a0) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := Tamarin.fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Key] at hm
  · simp [Secret] at hm
  · simp [Dec___VARIANT_2] at hm
  · simp [Dec___VARIANT_1] at hm
  · simp only [SeedA, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.State.injEq] at hf
      exact (.inl ⟨pre, σ, hs, hstep, rfl, hf⟩)
  · simp only [SeedB, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.State.injEq] at hf
      exact (.inr ⟨pre, σ, hs, hstep, rfl, hf⟩)
  · simp [Use] at hm
  · simp [Use_PE_1] at hm
  · simp [Unreachable] at hm
  · simp [NaturalSeedOne] at hm
  · simp [NaturalSeedTwo] at hm
  · simp [NaturalUse] at hm

theorem natOf?_node (f : String) (xs : List Bytes) : natOf? (node f xs) = none := by
  simp [natOf?, bytes_disjoint.lit_node]

/-- **Below a number there are only smaller numbers** (Tamarin's `S_nat` and `S_invalid`; as in
    `Distribution/examples/regression/trace/nat_subterm_sorts/Proofs.lean`). -/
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

/-- No number is below itself. -/
theorem not_strictSubtermN_self {x : Bytes} (hx : isNat x = true) : ¬ StrictSubtermN x x := fun h => by
  obtain ⟨m, n, hm, hn, hlt⟩ := lt_of_strictSubtermN h hx
  rw [hm] at hn
  cases hn
  omega

/-! ## The lemmas that Tamarin falsifies (no trace) -/

/-- `Pruned()` is logged only by `Unreachable`, which consumes `State('unseeded')`; only `SeedA`
    and `SeedB` store `State` facts, `State('a')` and `State('b')`. -/
theorem pruned_family_unreachable_proof : ¬ pruned_family_unreachable := by
  rintro ⟨tr, h, _, _, i, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := SapicR.step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Key, Secret, Dec___VARIANT_2, Dec___VARIANT_1, SeedA, SeedB, Use, Use_PE_1, Unreachable, NaturalSeedOne, NaturalSeedTwo, NaturalUse] at hm; done)
  obtain ⟨u, -, hu, -⟩ := SapicR.prem0_linear hst rfl
  rcases origin_State hes hu with ⟨-, -, -, -, -, e⟩ | ⟨-, -, -, -, -, e⟩
  · exact absurd (pub_eq_pub.1 e) (by decide)
  · exact absurd (pub_eq_pub.1 e) (by decide)

/-- `NaturalUsed(%1 %+ %1)` is logged only by `NaturalUse`, together with
    `Restr_NaturalUse_1(%1 %+ %1)`, whose restriction asks `%1 %+ %1 << %1 %+ %1`: no number is
    below itself. -/
theorem embedded_restriction_second_proof : ¬ embedded_restriction_second := by
  rintro ⟨tr, h, _, hr, i, hi⟩
  obtain ⟨r, σ, b, hr', -, ha, hall⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Key, Secret, Dec___VARIANT_2, Dec___VARIANT_1, SeedA, SeedB, Use, Use_PE_1, Unreachable, NaturalSeedOne, NaturalSeedTwo, NaturalUse] at ha; done)
  have hx := hr.1 _ _ (hall (Action.Restr_NaturalUse_1 σ.x) (by simp [NaturalUse]))
  simp only [NaturalUse, List.mem_cons, Action.NaturalUsed.injEq, reduceCtorEq, List.not_mem_nil, or_false] at ha
  rw [← ha] at hx
  exact not_strictSubtermN_self (by simp [natOne, natPlus_natVal, isNat, natOf?_natVal]) hx

/-- `Secret(m)` has a fresh value `m` (rule `Secret`), and `Unreduced(m)` is logged only by
    `Dec___VARIANT_1` with `m = sdec(x, k)`, whose guard says that `sdec(x, k)` does not reduce:
    the application itself, not a fresh value. -/
theorem unreduced_secret_proof : ¬ unreduced_secret := by
  rintro ⟨tr, h, _, _, m, i, j, hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := SapicR.step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Key, Secret, Dec___VARIANT_2, Dec___VARIANT_1, SeedA, SeedB, Use, Use_PE_1, Unreachable, NaturalSeedOne, NaturalSeedTwo, NaturalUse] at hm; done)
  obtain ⟨p', r', σ', hs', hst', rfl, hm'⟩ := SapicR.step_of trace_disjoint hes hj
  rcases mem_rules hst'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Key, Secret, Dec___VARIANT_2, Dec___VARIANT_1, SeedA, SeedB, Use, Use_PE_1, Unreachable, NaturalSeedOne, NaturalSeedTwo, NaturalUse] at hm'; done)
  have hwf := hst'.wf
  simp only [Secret, List.mem_singleton, Action.Secret.injEq] at hm
  simp only [Dec___VARIANT_1, List.mem_singleton, Action.Unreduced.injEq] at hm'
  have hn := hwf.2.2
  simp only [Semantics.Signature.normalApps, Semantics.Signature.rootNormal, List.all_cons, List.all_nil, Bool.and_true,
    decide_eq_true_eq] at hn
  have hf : isFresh m = true := by
    rw [hm]; simp [Secret.m, freshVec_get, isFresh_freshValue]
  rw [hm', hn] at hf
  simp [acNode, isFresh, bytes_disjoint.rnd_node] at hf

/-! ## The replay's traces -/

/-- The restriction of `NaturalUse`'s embedded `_restrict(x << %1 %+ %1)` on a concrete trace, by
    evaluation: each `Restr_NaturalUse_1(x)` has `x = %1`. -/
theorem restrictions_of_check {tr : ExecTrace}
    (hc : (actionsOf (A := Action) tr).all (fun p => match p.2 with
      | .user (.Restr_NaturalUse_1 x) => natOf? x == some 1
      | _ => true) = true) : Restrictions tr := by
  refine ⟨fun x i hi => ?_, trivial⟩
  have := List.all_eq_true.1 hc _ ((actionAt_iff tr i _).1 hi)
  simp only [beq_iff_eq] at this
  exact .nat (n := 2) this (by simp [natOne, natPlus_natVal, natOf?_natVal]) (by decide)

namespace DecryptedReachable

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Key.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ k := (.fresh 0 : GTerm).eval sig } : Secret.Vars), [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 ((by native_decide : Tamarin.isFresh ((.fresh 0 : GTerm).eval sig) = true))
def i3 : transition.Input := ⟨.isend, (.app "senc" [.fresh 3, .fresh 0] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 5) _ (by native_decide))
def i4 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ «z.2» := (.fresh 3 : GTerm).eval sig, «k.1» := (.fresh 0 : GTerm).eval sig } : Dec___VARIANT_2.Vars), [7, 2])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (⟨GTerm.isNormal_eval sig (.fresh 3) (by native_decide), GTerm.isNormal_eval sig (.fresh 0) (by native_decide)⟩)

theorem reachable : s4.Reachable transition := r4

theorem linear : Linear Action s4 := linear_of_nodup s4 (by native_decide)

end DecryptedReachable

namespace UnreducedReachable

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "?x" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?x") _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Key.Vars), [])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (trivial)
def i3 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ «x.2» := (.pub "?x" : GTerm).eval sig, «k.1» := (.fresh 2 : GTerm).eval sig } : Dec___VARIANT_1.Vars), [1, 4])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (⟨GTerm.isNormal_eval sig (.pub "?x") (by native_decide), GTerm.isNormal_eval sig (.fresh 2) (by native_decide), (show Tamarin.Semantics.Signature.normalApps sig _ = true by native_decide)⟩)

theorem reachable : s3.Reachable transition := r3

theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)

end UnreducedReachable

namespace FirstSpecializationReachable

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨4, by decide⟩, ((⟨⟩ : SeedA.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ x := (.pub "a" : GTerm).eval sig } : Use.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig (.pub "a") (by native_decide))

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

end FirstSpecializationReachable

namespace SecondSpecializationReachable

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨5, by decide⟩, ((⟨⟩ : SeedB.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ x := (.pub "b" : GTerm).eval sig } : Use.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig (.pub "b") (by native_decide))

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

end SecondSpecializationReachable

namespace ExistingRuleReachable

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨7, by decide⟩, ((⟨⟩ : Use_PE_1.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)

theorem reachable : s1.Reachable transition := r1

theorem linear : Linear Action s1 := linear_of_nodup s1 (by native_decide)

end ExistingRuleReachable

namespace EmbeddedRestrictionFirst

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨9, by decide⟩, ((⟨⟩ : NaturalSeedOne.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.rule ⟨11, by decide⟩, (({ x := (.pub "'1" : GTerm).eval sig } : NaturalUse.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig (.pub "'1") (by native_decide))

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

end EmbeddedRestrictionFirst

namespace EmbeddedRestrictionRepeated

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨9, by decide⟩, ((⟨⟩ : NaturalSeedOne.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.rule ⟨11, by decide⟩, (({ x := (.pub "'1" : GTerm).eval sig } : NaturalUse.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig (.pub "'1") (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨9, by decide⟩, ((⟨⟩ : NaturalSeedOne.Vars), [])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (trivial)
def i4 : transition.Input := ⟨.rule ⟨11, by decide⟩, (({ x := (.pub "'1" : GTerm).eval sig } : NaturalUse.Vars), [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (GTerm.isNormal_eval sig (.pub "'1") (by native_decide))

theorem reachable : s4.Reachable transition := r4

theorem linear : Linear Action s4 := linear_of_nodup s4 (by native_decide)

end EmbeddedRestrictionRepeated

theorem decrypted_reachable_proof : decrypted_reachable :=
  ⟨DecryptedReachable.s4, DecryptedReachable.reachable, DecryptedReachable.linear,
    restrictions_of_check (by native_decide), (.fresh 3 : GTerm).eval sig, 8,
    (actionAt_iff _ _ _).2 (by native_decide)⟩

theorem unreduced_reachable_proof : unreduced_reachable :=
  ⟨UnreducedReachable.s3, UnreducedReachable.reachable, UnreducedReachable.linear,
    restrictions_of_check (by native_decide), (.app "sdec" [.pub "?x", .fresh 2] : GTerm).eval sig, 5,
    (actionAt_iff _ _ _).2 (by native_decide)⟩

theorem first_specialization_reachable_proof : first_specialization_reachable :=
  ⟨FirstSpecializationReachable.s2, FirstSpecializationReachable.reachable,
    FirstSpecializationReachable.linear, restrictions_of_check (by native_decide), 2,
    (actionAt_iff _ _ _).2 (by native_decide)⟩

theorem second_specialization_reachable_proof : second_specialization_reachable :=
  ⟨SecondSpecializationReachable.s2, SecondSpecializationReachable.reachable,
    SecondSpecializationReachable.linear, restrictions_of_check (by native_decide), 2,
    (actionAt_iff _ _ _).2 (by native_decide)⟩

theorem existing_rule_reachable_proof : existing_rule_reachable :=
  ⟨ExistingRuleReachable.s1, ExistingRuleReachable.reachable, ExistingRuleReachable.linear,
    restrictions_of_check (by native_decide), 0, (actionAt_iff _ _ _).2 (by native_decide)⟩

theorem embedded_restriction_first_proof : embedded_restriction_first :=
  ⟨EmbeddedRestrictionFirst.s2, EmbeddedRestrictionFirst.reachable, EmbeddedRestrictionFirst.linear,
    restrictions_of_check (by native_decide), 2, (actionAt_iff _ _ _).2 (by native_decide)⟩

theorem embedded_restriction_repeated_proof : embedded_restriction_repeated :=
  ⟨EmbeddedRestrictionRepeated.s4, EmbeddedRestrictionRepeated.reachable,
    EmbeddedRestrictionRepeated.linear, restrictions_of_check (by native_decide), natOne, 2, 6,
    (actionAt_iff _ _ _).2 (by native_decide), (actionAt_iff _ _ _).2 (by native_decide), by decide⟩

end PartialEvaluationExport

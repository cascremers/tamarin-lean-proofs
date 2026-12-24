import Distribution.examples.features.predicates.functionappl.Theory
import Tamarin.Proofs.Formulas
import Tamarin.Proofs.Rules
import TamarinDyLean.Replay.Semantics

/- This is a DSL-only witness. Tamarin rejects the original input.
The attacker supplies a pair of identical public messages to C. -/

#tamarin_dylean minimal_predicates.deep as minimal_predicates.Replay
namespace minimal_predicates.Replay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "a", .pub "a"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "a")]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "a", .pub "a"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig minimal_predicates.C.deep bs2 (by native_decide) (by native_decide))
#tamarin_model_correspondence
namespace At2
theorem reachable : s2.Reachable transition := r2
theorem linear : Linear TamarinDyLean.DFact s2 := linear_of_nodup s2 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s2 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem equal_proof : equal := (semantics_iff minimal_predicates.equal.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s2, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s2) (by native_decide)⟩
end Claim1
end At2
end minimal_predicates.Replay

open Tamarin.Semantics Tamarin.DSL
namespace minimal_predicates
theorem one_smaller_two_proof : one_smaller_two := by
  rw [one_smaller_two, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr ha θ hθ
  simp only [one_smaller_two.deep]
  tamarin_sat
  rintro x hx y hy t ⟨k, g, S', _, hk, hf⟩
  have rules : minimal_predicates.deep.rules = [A.deep, B.deep, C.deep] := rfl
  have hg := Theory.isGroundInstance_of_action (hr.step_at hk).2.1 hf (by simp)
  simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
  rcases hg with ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
  · simp [Rule.inst, Fact.inst, A.deep, Term.inst_var] at hf
    refine ⟨x, hx, ?_⟩
    have e := Msg.cls_eq_iff.mp hf.1
    exact .trans (.cong "union" [] [x] e)
      (.trans (.cong "union" [_] [] e) (Msg.cls_eq_iff.mp hf.2).symm)
  · simp [Rule.inst, Fact.inst, B.deep] at hf
  · simp [Rule.inst, Fact.inst, C.deep] at hf

/- A model of these four equations. Pairs carry both projections. A union
has the sum of its operands' positive weights, so it cannot absorb either. -/
private inductive Value where
  | atom (extra : Nat)
  | pair (left right : Value)

private def weight : Value → Nat
  | .atom n => n + 1
  | .pair _ _ => 1

private def combine (x y : Value) := Value.atom (weight x + weight y - 1)

private theorem add_weight (x y : Value) : weight (combine x y) = weight x + weight y := by
  cases x <;> cases y <;> simp [combine, weight] <;> omega

private def interp (f : FunctionSymbolName) : List Value → Value
  | [x,y] => if f = FunctionSymbolName.mk "pair" then .pair x y else combine x y
  | [.pair x y] => if f = FunctionSymbolName.mk "fst" then x else y
  | _ => .atom 0

private def val : Msg FV PV → Value
  | .app f args => interp f (args.map val)
  | _ => .atom 0

private theorem union_val (a b : Msg FV PV) :
    val (.app "union" [a,b]) = combine (val a) (val b) := by
  rw [val]
  rfl

private theorem val_eq {a b : Msg FV PV} (h : EqE deep.sig.equations a b) : val a = val b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cong f pre post _ ih => simp only [val, List.map_append, List.map_cons, ih]
  | inst h θ =>
    change _ ∈ [_, _, _, _] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · change val (.app "fst" [.app "pair" [θ 0, θ 1]]) = val (θ 0)
      simp only [val, List.map_cons, List.map_nil]
      rfl
    · change val (.app "snd" [.app "pair" [θ 0, θ 1]]) = val (θ 1)
      simp only [val, List.map_cons, List.map_nil]
      rfl
    · change val (.app "union" [θ 0, .app "union" [θ 1, θ 2]]) =
        val (.app "union" [.app "union" [θ 0, θ 1], θ 2])
      simp only [union_val]
      conv => lhs; rw [combine]
      conv => rhs; rw [combine]
      rw [add_weight, add_weight, Nat.add_assoc]
    · change val (.app "union" [θ 0, θ 1]) = val (.app "union" [θ 1, θ 0])
      simp only [union_val]
      simp [combine, Nat.add_comm]

theorem unequal_proof : unequal := by
  rw [unequal, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr ha θ hθ
  have sm := ha Restr_A_1.deep (by simp [deep]) θ hθ
  simp only [Restr_A_1.deep] at sm
  tamarin_sat at sm
  simp only [unequal.deep]
  tamarin_sat
  rintro x hx y hy t ⟨k, g, S', rfl, hk, hf⟩ he
  have rules : minimal_predicates.deep.rules = [A.deep, B.deep, C.deep] := rfl
  have hg := Theory.isGroundInstance_of_action (hr.step_at hk).2.1 hf (by simp)
  simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
  rcases hg with ⟨σ, hσ, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
  · simp [Rule.inst, Fact.inst, A.deep, Term.inst_var] at hf
    obtain ⟨z, _, hsum⟩ := sm x hx y hy _
      ⟨k, _, S', rfl, hk, by simp [Rule.inst, Fact.inst, A.deep, Term.inst_var, hf.1, hf.2]⟩
    have e := val_eq (hsum.trans he.symm)
    rw [union_val] at e
    have size := add_weight (val x) (val z)
    rw [e] at size
    generalize val z = v at size
    cases v <;> simp [weight] at size
  · simp [Rule.inst, Fact.inst, B.deep] at hf
  · simp [Rule.inst, Fact.inst, C.deep] at hf
end minimal_predicates

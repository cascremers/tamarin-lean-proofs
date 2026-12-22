import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace SpdmPK
open Tamarin.Semantics CausalPredecessor StateProvenance

/-- A session identifier and its associated fields originate at an action
in the current firing or are inherited together from an earlier state. -/
def carries (src dst : TermProjection) (views : List TermProjection) (r : Rule) :=
  let has := fun k =>
    r.actions.any (fun a => src.raw a == some k) ||
    r.premises.any (fun p => key ⟨.pub,.app⟩ views p == some k)
  r.actions.all (fun a => (dst.raw a).all has) &&
    r.conclusions.all (fun c => (key ⟨.pub,.app⟩ views c).all has)

theorem origin {T : Theory} {tr : Trace FV PV T.sig.equations}
    (src dst : TermProjection) (views : List TermProjection)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (carries src dst views) = true)
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t f} (seen : tr.actionOccursAt f t) {k : List (MsgE FV PV T.sig.equations)}
    (held : TermProjection.ground _ dst f = some k) :
    ∃ u a, tr.actionOccursAt a u ∧ TermProjection.ground _ src a = some k ∧ (u < t ∨ u = t) := by
  let goal := fun time => ∃ u a, tr.actionOccursAt a u ∧
    TermProjection.ground _ src a = some k ∧ (u < time ∨ u = time)
  let inv := fun time p => key (KeyExpr.classAlgebra FV PV T.sig.equations) views p = some k → goal time
  have step {time r σ} (fire : FiringAt T tr time r σ)
      (ih : ∀ p ∈ r.premises, ∃ u, u < time ∧ inv u (p.inst _ σ))
      {xs : List TheoryTerm} (eq : xs.map (fun x => (x.inst σ).cls T.sig.equations) = k)
      (has : (r.actions.any (fun a => src.raw a == some xs) ||
        r.premises.any (fun p => key ⟨.pub,.app⟩ views p == some xs)) = true) : goal time := by
    rcases Bool.or_eq_true_iff.mp has with now | prior
    · obtain ⟨a,ha,h⟩ := List.any_eq_true.mp now
      refine ⟨time,_,fire.action a ha,?_,.inr rfl⟩
      rw [TermProjection.natural,beq_iff_eq.mp h,Option.map_some,eq]
    · obtain ⟨p,hp,h⟩ := List.any_eq_true.mp prior
      obtain ⟨u,lt,prev⟩ := ih p hp
      obtain ⟨v,a,action,data,earlier⟩ := prev (by rw [key_inst,beq_iff_eq.mp h,Option.map_some,eq])
      refine ⟨v,a,action,data,.inl ?_⟩
      rcases earlier with before | rfl
      · exact Std.lt_trans before lt
      · exact lt
  obtain ⟨ep,he,σ,fire,rfl⟩ := T.firing_of_action valid seen
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  rw [TermProjection.natural,Option.map_eq_some_iff] at held
  obtain ⟨xs,raw,eq⟩ := held
  apply step fire _ eq
  · have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)).1 a
      (List.mem_filter.mp ha).1
    change dst.raw a = some xs at raw
    simpa only [raw,Option.all_some] using h
  · apply fire.premise_invariant inv
    intro u s τ prior hs ih c hc data
    rw [key_inst,Option.map_eq_some_iff] at data
    obtain ⟨ys,raw,same⟩ := data
    apply step prior ih same
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked s hs)).2 c hc
    simpa only [raw,Option.all_some] using h

end SpdmPK

namespace SpdmPK
open Tamarin.Semantics CausalPredecessor

theorem originArgs {T : Theory} {tr : Trace FV PV T.sig.equations}
    (src dst : TermProjection) (views : List TermProjection) (n : Nat)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (carries src dst views) = true)
    (typed : (T.actionPatterns src.name).all (fun a =>
      !a.persistent && a.args.length == n && a.args.all (Term.declared T.sig)) = true)
    (hn : T.sig.nat = false)
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t f} (seen : tr.actionOccursAt f t) {k : List (MsgE FV PV T.sig.equations)}
    (held : TermProjection.ground _ dst f = some k) :
    ∃ (u : Rat) (xs : Fin n → Msg FV PV), (∀ i, (xs i).Built T.sig) ∧
      (let a : GFact FV PV T.sig.equations := ⟨src.name,false,(List.ofFn xs).map (Msg.cls _)⟩
       tr.actionOccursAt a u ∧ TermProjection.ground _ src a = some k) ∧ (u < t ∨ u = t) := by
  obtain ⟨u,a,act,h,lt⟩ := origin src dst views checked valid seen held
  have name : a.name = src.name := by
    unfold TermProjection.ground TermProjection.key at h
    split at h
    · exact ‹_ ∧ _›.1
    · contradiction
  obtain ⟨xs,built,rfl⟩ := T.action_arguments src.name n (by intro h; rw [hn] at h; contradiction) typed valid act name
  exact ⟨u,xs,built,⟨act,h⟩,lt⟩

end SpdmPK

import External.marmot.distributed_convergence_v0.FixtureInvariant
import TamarinDyLean.ProtocolProofs.FiringOrigin

namespace distributed_convergence_v0.Delivery
open Tamarin.Semantics Fixtures FiniteRows

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev sourceTheory := distributed_convergence_v0.deep
abbrev Q := MsgE FV PV E
abbrev tag := "delivery_order_robustness"

private theorem scenarioTag {tr : Trace FV PV E}
    (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {t u : Rat} {run : Q} {a b : String}
    (left : tr.actionOccursAt ⟨"Scenario",false,[run,lit a]⟩ t)
    (right : tr.actionOccursAt ⟨"Scenario",false,[run,lit b]⟩ u) : a = b := by
  have consumes : (sourceTheory.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Scenario" 0) = true := by decide +kernel
  have eq := Theory.action_determined_by_fresh valid (by decide +kernel) "Scenario" (by decide +kernel) run
    (f := ⟨"Scenario",false,[run,lit a]⟩) (h := ⟨"Scenario",false,[run,lit b]⟩) rfl rfl (by
      intro g inst h
      rcases h with l | r
      · exact consumes_fresh_argument inst l 0 consumes rfl
      · exact consumes_fresh_argument inst r 0 consumes rfl) left right
  exact lit_inj _ _ (List.cons.inj (List.cons.inj (congrArg (fun f : GFact FV PV E => f.args) eq)).2).1

private def elsewhere (ep : Rule × Fact TheoryTerm) : Bool :=
  ep.2.args[0]?.any fun run => ep.1.actions.any fun a => match a.args with
    | [x,.pub s] => a.name == "Scenario" && !a.persistent && run == x && s != tag
    | _ => false

private def normalized (ep : Rule × Fact TheoryTerm) : Bool :=
  ep.1.actions.contains ⟨"DeliveryInputsNormalized",false,ep.2.args.take 2⟩

private theorem otherSetup {ep : Rule × Fact TheoryTerm} (check : elsewhere ep = true) :
    ∃ x s, ep.2.args[0]? = some x ∧ s ≠ tag ∧ (⟨"Scenario",false,[x,.pub s]⟩ : Fact TheoryTerm) ∈ ep.1.actions := by
  unfold elsewhere at check
  cases head : ep.2.args[0]? with
  | none => simp [head] at check
  | some x =>
    simp only [head,Option.any_some] at check
    obtain ⟨⟨name,pers,args⟩,mem,matchArgs⟩ := List.any_eq_true.mp check
    split at matchArgs
    next y s same =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at matchArgs
      obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,ne⟩ := matchArgs
      change args = [x,.pub s] at same
      exact ⟨_,s,rfl,ne,same ▸ mem⟩
    next => contradiction

theorem viewOrigin {tr : Trace FV PV E}
    (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {run client : Q} {t start : Rat} {r σ} (fire : FiringAt sourceTheory tr t r σ)
    (scenario : tr.actionOccursAt ⟨"Scenario",false,[run,lit tag]⟩ start)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (name : p.name = "View" ∨ p.name = "ThreeView")
    (key : (p.inst E σ).args.take 2 = [run,client]) :
    ∃ u, tr.actionOccursAt ⟨"DeliveryInputsNormalized",false,[run,client]⟩ u ∧ u < t := by
  have check : (sourceTheory.producers p.name).all (fun ep => normalized ep || elsewhere ep) = true := by
    rcases name with eq | eq <;> rw [eq] <;> decide +kernel
  obtain ⟨ep, he, τ, u, earlier, init, same⟩ := fire.origin p hp
  have prefixEq := (congrArg (fun f : GFact FV PV E => f.args.take 2) same).trans key
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check ep he) with yes | other
  · have seen := init.action _ (List.contains_iff_mem.mp yes)
    refine ⟨u,?_,earlier⟩
    rw [← prefixEq]
    simpa only [Fact.inst,List.map_take] using seen
  · obtain ⟨x,s,hx,ne,hact⟩ := otherSetup other
    have headEq := congrArg (fun xs : List Q => xs[0]?) prefixEq
    change ((ep.2.args.map (fun v => (v.inst τ).cls E)).take 2)[0]? = some run at headEq
    simp [List.getElem?_map, hx] at headEq
    have seen := init.action _ hact
    change tr.actionOccursAt ⟨"Scenario",false,[(x.inst τ).cls E,lit s]⟩ u at seen
    rw [headEq] at seen
    exact (ne (scenarioTag valid seen scenario)).elim

end distributed_convergence_v0.Delivery

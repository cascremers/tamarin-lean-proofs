import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.Replay.Kernel

namespace Proposal.PROVE_HonestStepAExcludesAttackerStartedA
open Tamarin.Semantics CausalPredecessor

theorem proof : Proposal.PROVE_HonestStepAExcludesAttackerStartedA := by
  intro tr adm θ _ sid _ cid _ uidA1 _ uidA2 _ idA1 _ idA2 _ uidB1 _ uidB2 _ idB1 _ idB2 _ rk1 _ rk2 _ i j ⟨step, init⟩
  let cls (m : Msg FV PV) := m.cls Proposal.deep.sig.equations
  let route : Route := ⟨[⟨"HonestCreateDynamicState", false, some [0]⟩, ⟨"AttackerCreateDynamicStateB", false, some [1]⟩],
    [⟨"DynamicStateA", false, some [0]⟩], [⟨"HonestStepA", false, some [0]⟩]⟩
  obtain ⟨prior,f,occurred,⟨p,hp,same⟩,_⟩ := route.sound (by decide +kernel)
    [cls sid] adm.1 step ⟨_, .head _, rfl⟩
  change p ∈ [⟨"HonestCreateDynamicState", false, some [0]⟩, ⟨"AttackerCreateDynamicStateB", false, some [1]⟩] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨xs,_,rfl⟩ := Projection.arguments ⟨"HonestCreateDynamicState", false, some [0]⟩ Proposal.deep 6
      (by intro h; contradiction) (by decide +kernel) adm.1 occurred same
    change some [cls (xs 0)] = some [cls sid] at same
    have key := (List.cons.inj (Option.some.inj same)).1
    have times := Theory.fresh_action_time adm.1 (by decide +kernel) 0 1
      (by change (Proposal.deep.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "HonestCreateDynamicState" 0) = true; decide +kernel) (by simp only [Fact.inst]; decide +kernel)
      (x := cls sid) (by change some (cls (xs 0)) = some (cls sid); rw [key]) rfl occurred init
    subst prior
    exact Theory.exclusive_actions adm.1 "HonestCreateDynamicState" "AttackerCreateDynamicStateA" rfl rfl (by decide +kernel) occurred init
  · obtain ⟨xs,_,rfl⟩ := Projection.arguments ⟨"AttackerCreateDynamicStateB", false, some [1]⟩ Proposal.deep 7
      (by intro h; contradiction) (by decide +kernel) adm.1 occurred same
    change some [cls (xs 1)] = some [cls sid] at same
    have key := (List.cons.inj (Option.some.inj same)).1
    have times := Theory.fresh_action_time adm.1 (by decide +kernel) 1 1
      (by change (Proposal.deep.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "AttackerCreateDynamicStateB" 1) = true; decide +kernel) (by simp only [Fact.inst]; decide +kernel)
      (x := cls sid) (by change some (cls (xs 1)) = some (cls sid); rw [key]) rfl occurred init
    subst prior
    exact Theory.exclusive_actions adm.1 "AttackerCreateDynamicStateB" "AttackerCreateDynamicStateA" rfl rfl (by decide +kernel) occurred init

#tamarin_check_axioms proof
end Proposal.PROVE_HonestStepAExcludesAttackerStartedA

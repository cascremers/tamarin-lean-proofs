import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.Replay.Kernel

namespace Proposal
open Tamarin.Semantics CausalPredecessor

theorem PROVE_StepCreateDynamicStateOrdered.proof : PROVE_StepCreateDynamicStateOrdered := by
  intro tr adm θ _ sid _ uidA1 _ uidA2 _ idA1 _ idA2 _ uidB1 _ uidB2 _ idB1 _ idB2 _ rk1 _ rk2 _ i j ⟨first, step⟩
  let cls (m : Msg FV PV) := m.cls Proposal.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred,same⟩, earlier⟩ := priorArguments Proposal.deep
    ⟨"CreateDynamicState", false, some [0, 1, 2, 3, 4]⟩ ⟨"Step", false, some [0, 1, 2, 3, 4]⟩
    [⟨"CompromisedDynamicStateA", false, some [1, 2, 3, 4, 5]⟩, ⟨"CompromisedDynamicStateB", false, some [1, 2, 3, 4, 5]⟩, ⟨"DynamicStateA", false, some [0, 1, 2, 3, 4]⟩, ⟨"DynamicStateB", false, some [0, 1, 2, 3, 4]⟩, ⟨"UpdateDynamicStateB", true, some [0, 1, 2, 3, 4]⟩] 6 (by decide +kernel) (by decide +kernel)
    (by intro enabled; contradiction) adm.1 step (k := [cls sid, cls uidA2, cls idA2, cls uidB2, cls idB2]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4)] = some [cls sid, cls uidA2, cls idA2, cls uidB2, cls idB2] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2, h3, h4⟩ := same
  change tr.actionOccursAt ⟨"CreateDynamicState", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5)]⟩ prior at occurred
  rw [h0, h1, h2, h3, h4] at occurred
  have times := Theory.fresh_action_time adm.1 (by decide +kernel) 0 0
    (by simp only [Fact.inst]; decide +kernel) (by simp only [Fact.inst]; decide +kernel) rfl rfl first occurred
  subst prior
  have facts := Theory.sameTimeAction adm.1 "CreateDynamicState" (by decide +kernel) rfl rfl first occurred
  have args := congrArg Fact.args facts
  change [cls sid, cls uidA1, cls idA1, cls uidB1, cls idB1, cls rk1] = [cls sid, cls uidA2, cls idA2, cls uidB2, cls idB2, cls (xs 5)] at args
  simp only [List.cons.injEq, true_and, and_true] at args
  exact ⟨⟨⟨⟨earlier, Msg.cls_eq_iff.mp args.1⟩, Msg.cls_eq_iff.mp args.2.1⟩,
    Msg.cls_eq_iff.mp args.2.2.1⟩, Msg.cls_eq_iff.mp args.2.2.2.1⟩

#tamarin_check_axioms PROVE_StepCreateDynamicStateOrdered.proof
end Proposal

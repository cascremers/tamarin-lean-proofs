import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.Replay.Kernel

namespace Proposal
open Tamarin.Semantics CausalPredecessor

theorem PROVE_AttackerStepAWellfounded.proof : PROVE_AttackerStepAWellfounded := by
  intro tr adm θ _ sid _ cid _ uidA _ idA _ uidB _ idB _ rk _ t seen
  let cls (m : Msg FV PV) := m.cls Proposal.deep.sig.equations
  let route : Route := ⟨[⟨"CompromiseDynamicStateA", false, some [0, 1, 2, 3, 4, 5]⟩, ⟨"AttackerCreateDynamicStateA", false, some [0, 1, 2, 3, 4, 5]⟩], [⟨"CompromisedDynamicStateA", false, some [0, 1, 2, 3, 4, 5]⟩], [⟨"AttackerStepA", false, some [0, 1, 2, 3, 4, 5]⟩]⟩
  obtain ⟨prior, f, occurred, ⟨p,hp,same⟩, earlier⟩ := route.sound (by decide +kernel)
    [cls cid, cls sid, cls uidA, cls idA, cls uidB, cls idB] adm.1 seen ⟨_, .head _, rfl⟩
  change p ∈ [⟨"CompromiseDynamicStateA", false, some [0, 1, 2, 3, 4, 5]⟩, ⟨"AttackerCreateDynamicStateA", false, some [0, 1, 2, 3, 4, 5]⟩] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨xs,built,rfl⟩ := Projection.arguments ⟨"CompromiseDynamicStateA", false, some [0, 1, 2, 3, 4, 5]⟩ Proposal.deep 7
      (by intro enabled; contradiction) (by decide +kernel) adm.1 occurred same
    change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5)] = some [cls cid, cls sid, cls uidA, cls idA, cls uidB, cls idB] at same
    simp only [Option.some.injEq, List.cons.injEq, and_true] at same
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := same
    change tr.actionOccursAt ⟨"CompromiseDynamicStateA", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5), cls (xs 6)]⟩ prior at occurred
    rw [h0, h1, h2, h3, h4, h5] at occurred
    exact Or.inl ⟨xs 6, built 6, prior, occurred, earlier⟩
  · obtain ⟨xs,built,rfl⟩ := Projection.arguments ⟨"AttackerCreateDynamicStateA", false, some [0, 1, 2, 3, 4, 5]⟩ Proposal.deep 7
      (by intro enabled; contradiction) (by decide +kernel) adm.1 occurred same
    change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5)] = some [cls cid, cls sid, cls uidA, cls idA, cls uidB, cls idB] at same
    simp only [Option.some.injEq, List.cons.injEq, and_true] at same
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := same
    change tr.actionOccursAt ⟨"AttackerCreateDynamicStateA", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5), cls (xs 6)]⟩ prior at occurred
    rw [h0, h1, h2, h3, h4, h5] at occurred
    exact Or.inr ⟨xs 6, built 6, prior, occurred, earlier⟩

#tamarin_check_axioms PROVE_AttackerStepAWellfounded.proof
end Proposal

import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS25_3_presentation_request_is_triggered_by_holder.proof : CS25_3_presentation_request_is_triggered_by_holder := by
  intro tr admissible θ _ pid _ v _ h _ req _ time_requested event
  let cls (m : Msg FV PV) := m.cls Reference_SSI.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Reference_SSI.deep ⟨"ServiceRequested", false, some [0, 1, 2]⟩ ⟨"PresentationRequested", false, some [0, 2, 1]⟩
      [⟨"ServiceInteraction", false, some [0, 1, 2]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls pid, cls h, cls v]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls pid, cls h, cls v] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2⟩ := same
  change tr.actionOccursAt ⟨"ServiceRequested", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [h0, h1, h2] at occurred
  exact ⟨prior, occurred, earlier⟩

#tamarin_check_axioms CS25_3_presentation_request_is_triggered_by_holder.proof
end Reference_SSI

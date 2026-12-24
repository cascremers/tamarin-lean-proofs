import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS25_5_accepted_presentation_requires_checked_request_binding.proof : CS25_5_accepted_presentation_requires_checked_request_binding := by
  intro tr admissible θ _ v _ pid _ presentation _ req _ time_accepted event
  let cls (m : Msg FV PV) := m.cls Reference_SSI.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Reference_SSI.deep ⟨"RequestBindingChecked", false, some [0, 1, 2, 3]⟩ ⟨"PresentationAccepted", false, some [0, 1, 2, 3]⟩
      [⟨"BindingVerified", false, some [0, 1, 2, 3]⟩] 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls v, cls pid, cls presentation, cls req]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)] = some [cls v, cls pid, cls presentation, cls req] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2, h3⟩ := same
  change tr.actionOccursAt ⟨"RequestBindingChecked", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)]⟩ prior at occurred
  rw [h0, h1, h2, h3] at occurred
  exact ⟨prior, occurred, earlier⟩

#tamarin_check_axioms CS25_5_accepted_presentation_requires_checked_request_binding.proof
end Reference_SSI

import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS25_1_presentation_requires_consent.proof : CS25_1_presentation_requires_consent := by
  intro tr admissible θ _ pid _ h _ v _ presentation _ req _ time_sent event
  let cls (m : Msg FV PV) := m.cls Reference_SSI.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Reference_SSI.deep ⟨"ConsentGiven", false, some [0, 1, 2, 3]⟩ ⟨"PresentationSent", false, some [0, 1, 2, 4]⟩
      [⟨"PresentationBuild1", false, some [0, 2, 3, 4]⟩,
      ⟨"PresentationBuild2", false, some [0, 2, 3, 4]⟩,
      ⟨"PresentationBuildConsented1", false, some [0, 2, 3, 4]⟩,
      ⟨"PresentationBuildConsented2", false, some [0, 2, 3, 4]⟩] 6
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls pid, cls h, cls v, cls req]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)] = some [cls pid, cls h, cls v, cls req] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2, h3⟩ := same
  change tr.actionOccursAt ⟨"ConsentGiven", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5)]⟩ prior at occurred
  rw [h0, h1, h2, h3] at occurred
  exact ⟨xs 4, built 4, xs 5, built 5, prior, occurred, earlier⟩

#tamarin_check_axioms CS25_1_presentation_requires_consent.proof
end Reference_SSI

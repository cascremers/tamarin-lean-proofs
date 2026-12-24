import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS25_4_attributes_are_selected_before_item_is_added.proof : CS25_4_attributes_are_selected_before_item_is_added := by
  intro tr admissible θ _ pid _ h _ v _ req _ scred _ selAttrs _ time_added event
  let cls (m : Msg FV PV) := m.cls Reference_SSI.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Reference_SSI.deep ⟨"AttributesSelected", false, some [0, 1, 2, 3, 4, 5]⟩ ⟨"CredentialAddedToPresentation", false, some [0, 1, 2, 3, 4, 5]⟩
      [⟨"PresentationBuildAdding1", false, some [0, 2, 3, 4, 5, 6]⟩,
      ⟨"PresentationBuildAdding2", false, some [0, 2, 3, 4, 6, 7]⟩,
      ⟨"PresentationBuildConsented1", false, some [0, 2, 3, 4, 5, 6]⟩,
      ⟨"PresentationBuildConsented2", false, some [0, 2, 3, 4, 6, 7]⟩] 6
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls pid, cls h, cls v, cls req, cls scred, cls selAttrs]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5)] = some [cls pid, cls h, cls v, cls req, cls scred, cls selAttrs] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := same
  change tr.actionOccursAt ⟨"AttributesSelected", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5)]⟩ prior at occurred
  rw [h0, h1, h2, h3, h4, h5] at occurred
  exact ⟨prior, occurred, earlier⟩

#tamarin_check_axioms CS25_4_attributes_are_selected_before_item_is_added.proof
end Reference_SSI

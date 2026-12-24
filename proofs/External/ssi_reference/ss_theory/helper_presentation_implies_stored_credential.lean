import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem helper_presentation_implies_stored_credential.proof : helper_presentation_implies_stored_credential := by
  intro tr admissible θ _ pid _ h _ v _ req _ scred _ selAttrs _ time_added event
  let cls (m : Msg FV PV) := m.cls Reference_SSI.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Reference_SSI.deep ⟨"CredentialStored", false, some [2, 3]⟩ ⟨"CredentialAddedToPresentation", false, some [1, 4]⟩
      [⟨"StoredCredential", true, some [1, 2]⟩] 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls h, cls scred]) rfl
  change some [cls (xs 2), cls (xs 3)] = some [cls h, cls scred] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1⟩ := same
  change tr.actionOccursAt ⟨"CredentialStored", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)]⟩ prior at occurred
  rw [h0, h1] at occurred
  exact ⟨xs 0, built 0, xs 1, built 1, prior, occurred, earlier⟩

#tamarin_check_axioms helper_presentation_implies_stored_credential.proof
end Reference_SSI

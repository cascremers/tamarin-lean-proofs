import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS25_5_presented_credential_contains_issued_metadata.proof : CS25_5_presented_credential_contains_issued_metadata := by
  intro tr admissible θ _ pid _ h _ v _ req _ scred _ selAttrs _ time_added event
  let cls (m : Msg FV PV) := m.cls Reference_SSI.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Reference_SSI.deep ⟨"CredentialIssued", false, some [2, 4]⟩ ⟨"CredentialAddedToPresentation", false, some [1, 4]⟩
      [⟨"PendingCredentialDelivery", false, some [3, 4]⟩,
      ⟨"PresentationBuildAdding1", false, some [2, 5]⟩,
      ⟨"PresentationBuildAdding2", false, some [2, 6]⟩,
      ⟨"PresentationBuildConsented1", false, some [2, 5]⟩,
      ⟨"PresentationBuildConsented2", false, some [2, 6]⟩,
      ⟨"StoredCredential", true, some [1, 2]⟩] 5
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls h, cls scred]) rfl
  change some [cls (xs 2), cls (xs 4)] = some [cls h, cls scred] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1⟩ := same
  change tr.actionOccursAt ⟨"CredentialIssued", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4)]⟩ prior at occurred
  rw [h0, h1] at occurred
  exact ⟨xs 0, built 0, xs 1, built 1, xs 3, built 3, prior, occurred, earlier⟩

#tamarin_check_axioms CS25_5_presented_credential_contains_issued_metadata.proof
end Reference_SSI

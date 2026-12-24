import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem helper_stored_credential_implies_issuance.proof : helper_stored_credential_implies_issuance := by
  intro tr admissible θ _ iid _ w _ h _ scred _ time_stored event
  let cls (m : Msg FV PV) := m.cls Reference_SSI.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Reference_SSI.deep ⟨"CredentialIssued", false, some [0, 2, 4]⟩ ⟨"CredentialStored", false, some [0, 2, 3]⟩
      [⟨"PendingCredentialDelivery", false, some [0, 3, 4]⟩] 5
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls iid, cls h, cls scred]) rfl
  change some [cls (xs 0), cls (xs 2), cls (xs 4)] = some [cls iid, cls h, cls scred] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2⟩ := same
  change tr.actionOccursAt ⟨"CredentialIssued", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4)]⟩ prior at occurred
  rw [h0, h1, h2] at occurred
  exact ⟨xs 1, built 1, xs 3, built 3, prior, occurred, earlier⟩

#tamarin_check_axioms helper_stored_credential_implies_issuance.proof
end Reference_SSI

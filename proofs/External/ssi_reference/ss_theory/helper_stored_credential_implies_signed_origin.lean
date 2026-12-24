import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem helper_stored_credential_implies_signed_origin.proof : helper_stored_credential_implies_signed_origin := by
  intro tr admissible θ _ iid _ w _ h _ scred _ time_stored event
  let cls (m : Msg FV PV) := m.cls Reference_SSI.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Reference_SSI.deep ⟨"SignedCredentialOrigin", false, some [0]⟩ ⟨"CredentialStored", false, some [3]⟩
      [⟨"PendingCredentialDelivery", false, some [4]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls scred]) rfl
  change some [cls (xs 0)] = some [cls scred] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"SignedCredentialOrigin", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [same] at occurred
  exact ⟨xs 1, built 1, xs 2, built 2, prior, occurred, earlier⟩

#tamarin_check_axioms helper_stored_credential_implies_signed_origin.proof
end Reference_SSI

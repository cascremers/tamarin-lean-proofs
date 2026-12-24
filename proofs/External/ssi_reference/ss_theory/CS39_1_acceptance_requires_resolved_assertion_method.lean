import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS39_1_acceptance_requires_resolved_assertion_method.proof : CS39_1_acceptance_requires_resolved_assertion_method := by
  intro tr admissible θ _ v _ pid _ scred _ i _ ctype _ time_accepted event
  let cls (m : Msg FV PV) := m.cls Reference_SSI.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Reference_SSI.deep ⟨"VerificationMethodResolved", false, some [0, 1, 2, 3]⟩ ⟨"CredentialAccepted", false, some [0, 1, 2, 3]⟩
      [⟨"AuthorizationCheckPending", false, some [0, 1, 2, 3]⟩,
      ⟨"AuthorizationVerified", false, some [0, 1, 2, 3]⟩] 5
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls v, cls pid, cls scred, cls i]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)] = some [cls v, cls pid, cls scred, cls i] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2, h3⟩ := same
  change tr.actionOccursAt ⟨"VerificationMethodResolved", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4)]⟩ prior at occurred
  rw [h0, h1, h2, h3] at occurred
  exact ⟨xs 4, built 4, prior, occurred, earlier⟩

#tamarin_check_axioms CS39_1_acceptance_requires_resolved_assertion_method.proof
end Reference_SSI

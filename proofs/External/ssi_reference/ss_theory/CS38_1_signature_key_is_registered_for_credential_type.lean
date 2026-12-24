import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS38_1_signature_key_is_registered_for_credential_type.proof : CS38_1_signature_key_is_registered_for_credential_type := by
  intro tr admissible θ _ v _ pid _ scred _ i _ ctype _ pkI _ time_verified event
  let cls (m : Msg FV PV) := m.cls Reference_SSI.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Reference_SSI.deep ⟨"IssuerRegistered", false, some [0, 1, 2]⟩ ⟨"IssuerSignatureVerified", false, some [3, 5, 4]⟩
      [⟨"IssuerRegistryEntry", true, some [0, 1, 2]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls i, cls pkI, cls ctype]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls i, cls pkI, cls ctype] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2⟩ := same
  change tr.actionOccursAt ⟨"IssuerRegistered", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [h0, h1, h2] at occurred
  exact ⟨prior, occurred, earlier⟩

#tamarin_check_axioms CS38_1_signature_key_is_registered_for_credential_type.proof
end Reference_SSI

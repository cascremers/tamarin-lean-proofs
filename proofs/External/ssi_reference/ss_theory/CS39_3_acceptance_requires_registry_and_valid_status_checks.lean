import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS39_3_acceptance_requires_registry_and_valid_status_checks.proof : CS39_3_acceptance_requires_registry_and_valid_status_checks := by
  intro tr admissible θ _ v _ pid _ scred _ i _ ctype _ time_accepted event0
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) Reference_SSI.deep.sig.equations
  obtain ⟨prior0, xs0, built0, ⟨occurred0, same0⟩, earlier0⟩ :=
    priorTermArguments Reference_SSI.deep ⟨"IssuerAuthorizationChecked", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4]⟩ ⟨"CredentialAccepted", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4]⟩
      [⟨"AuthorizationVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4]⟩] 6
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls v, cls pid, cls scred, cls i, cls ctype]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs0 0), cls (xs0 1), cls (xs0 2), cls (xs0 3), cls (xs0 4)] = some [cls v, cls pid, cls scred, cls i, cls ctype] at same0
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same0
  obtain ⟨h0_0, h0_1, h0_2, h0_3, h0_4⟩ := same0
  change tr.actionOccursAt ⟨"IssuerAuthorizationChecked", false, [cls (xs0 0), cls (xs0 1), cls (xs0 2), cls (xs0 3), cls (xs0 4), cls (xs0 5)]⟩ prior0 at occurred0
  rw [h0_0, h0_1, h0_2, h0_3, h0_4] at occurred0
  obtain ⟨prior1, xs1, built1, ⟨occurred1, same1⟩, earlier1⟩ :=
    priorTermArguments Reference_SSI.deep ⟨"CredentialStatusChecked", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩ ⟨"CredentialAccepted", false, [.arg 0, .arg 1, .arg 2, .pub "valid"]⟩
      [⟨"CredentialStatusVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩] 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls v, cls pid, cls scred, cls (.pub "valid".toUTF8)]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs1 0), cls (xs1 1), cls (xs1 2), cls (xs1 3)] = some [cls v, cls pid, cls scred, cls (.pub "valid".toUTF8)] at same1
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same1
  obtain ⟨h1_0, h1_1, h1_2, h1_3⟩ := same1
  change tr.actionOccursAt ⟨"CredentialStatusChecked", false, [cls (xs1 0), cls (xs1 1), cls (xs1 2), cls (xs1 3)]⟩ prior1 at occurred1
  rw [h1_0, h1_1, h1_2, h1_3] at occurred1
  exact ⟨(xs0 5), built0 5, prior0, prior1, occurred0, occurred1, earlier0, earlier1⟩

#tamarin_check_axioms CS39_3_acceptance_requires_registry_and_valid_status_checks.proof
end Reference_SSI

import External.saml_sso.Shared.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP
open Tamarin.Semantics CausalPredecessor

theorem helper_tls_Sends_as_Server_Only_if_Compromised.proof : helper_tls_Sends_as_Server_Only_if_Compromised := by
  intro tr admissible θ _ A _ id _ m _ time_i event
  let cls (m : Msg FV PV) := m.cls SAML_signed_norelaystate_weakid_ClientSP.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments SAML_signed_norelaystate_weakid_ClientSP.deep ⟨"Compromise_Agent", false, some [0]⟩ ⟨"Adversary_Sends_as_Server", false, some [0]⟩
      [⟨"Agent_Compromised", true, some [0]⟩] 1
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls A]) rfl
  change some [cls (xs 0)] = some [cls A] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"Compromise_Agent", false, [cls (xs 0)]⟩ prior at occurred
  rw [same] at occurred
  exact ⟨prior, occurred⟩

#tamarin_check_axioms helper_tls_Sends_as_Server_Only_if_Compromised.proof
end SAML_signed_norelaystate_weakid_ClientSP

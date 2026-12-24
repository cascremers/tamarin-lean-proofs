import External.ssi_reference.ss_theory.ReplaySetup
import TamarinDyLean.ProtocolProofs.ActionOrigin
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace Reference_SSI
open Tamarin.Semantics

theorem helper_acceptance_has_atomic_valid_status_recheck.proof : helper_acceptance_has_atomic_valid_status_recheck := by
  intro tr admissible θ _ v _ pid _ scred _ i _ ctype _ time_accepted event
  obtain ⟨frame, origin, σ, sorted, eqn, together⟩ := Theory.action_frame admissible.1 event
  change frame ∈ [(Reference_SSI.deep.rules[30].actions[1], Reference_SSI.deep.rules[30].actions),
    (Reference_SSI.deep.rules[32].actions[1], Reference_SSI.deep.rules[32].actions)] at origin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at origin
  rcases origin with rfl | rfl
  · have hargs := congrArg Fact.args eqn
    change [Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"v", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"pid", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"scred", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"i", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"ctype", .msg⟩)] = [Msg.cls Reference_SSI.deep.sig.equations v, Msg.cls Reference_SSI.deep.sig.equations pid, Msg.cls Reference_SSI.deep.sig.equations scred, Msg.cls Reference_SSI.deep.sig.equations i, Msg.cls Reference_SSI.deep.sig.equations ctype] at hargs
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨h0, h1, h2, h3, h4⟩ := hargs
    have fact := together Reference_SSI.deep.rules[30].actions[0] (List.getElem_mem (l := Reference_SSI.deep.rules[30].actions) (n := 0) (by decide))
    change tr.actionOccursAt ⟨"CredentialStatusRevalidated", false, [Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"v", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"pid", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"scred", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (.pub "valid".toUTF8)]⟩ time_accepted at fact
    change tr.actionOccursAt ⟨"CredentialStatusRevalidated", false, [Msg.cls Reference_SSI.deep.sig.equations v, Msg.cls Reference_SSI.deep.sig.equations pid, Msg.cls Reference_SSI.deep.sig.equations scred, Msg.cls Reference_SSI.deep.sig.equations (.pub "valid".toUTF8)]⟩ time_accepted
    try simp only [Msg.cls_app, List.map_cons, List.map_nil] at fact ⊢
    first | exact fact | simpa only [h0, h1, h2, h3, h4] using fact | grind
  · have hargs := congrArg Fact.args eqn
    change [Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"v", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"pid", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"scred", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"i", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"ctype", .msg⟩)] = [Msg.cls Reference_SSI.deep.sig.equations v, Msg.cls Reference_SSI.deep.sig.equations pid, Msg.cls Reference_SSI.deep.sig.equations scred, Msg.cls Reference_SSI.deep.sig.equations i, Msg.cls Reference_SSI.deep.sig.equations ctype] at hargs
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨h0, h1, h2, h3, h4⟩ := hargs
    have fact := together Reference_SSI.deep.rules[32].actions[0] (List.getElem_mem (l := Reference_SSI.deep.rules[32].actions) (n := 0) (by decide))
    change tr.actionOccursAt ⟨"CredentialStatusRevalidated", false, [Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"v", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"pid", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"scred", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (.pub "valid".toUTF8)]⟩ time_accepted at fact
    change tr.actionOccursAt ⟨"CredentialStatusRevalidated", false, [Msg.cls Reference_SSI.deep.sig.equations v, Msg.cls Reference_SSI.deep.sig.equations pid, Msg.cls Reference_SSI.deep.sig.equations scred, Msg.cls Reference_SSI.deep.sig.equations (.pub "valid".toUTF8)]⟩ time_accepted
    try simp only [Msg.cls_app, List.map_cons, List.map_nil] at fact ⊢
    first | exact fact | simpa only [h0, h1, h2, h3, h4] using fact | grind

#tamarin_check_axioms helper_acceptance_has_atomic_valid_status_recheck.proof
end Reference_SSI

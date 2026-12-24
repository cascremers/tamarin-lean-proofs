import External.ssi_reference.ss_theory.CS39_2_acceptance_requires_issuer_signature
import External.ssi_reference.ss_theory.helper_signature_check_implies_item_verification
import External.ssi_reference.ss_theory.helper_item_verification_implies_presentation

namespace Reference_SSI
open Tamarin.Semantics

theorem CS39_5_accepted_credential_is_cryptographically_valid.proof :
    CS39_5_accepted_credential_is_cryptographically_valid := by
  intro tr adm θ hθ v hv pid hp scred hs i hi ctype hc accepted event
  obtain ⟨pkI, hk, signature, verified, t1⟩ :=
    CS39_2_acceptance_requires_issuer_signature.proof tr adm θ hθ v hv pid hp scred hs i hi ctype hc accepted event
  obtain ⟨started, checked, t2⟩ :=
    helper_signature_check_implies_item_verification.proof tr adm θ hθ v hv pid hp scred hs i hi ctype hc pkI hk signature verified
  obtain ⟨holder, hh, request, hr, attrs, ha, presented, added, t3⟩ :=
    helper_item_verification_implies_presentation.proof tr adm θ hθ v hv pid hp scred hs i hi ctype hc started checked
  refine ⟨pkI, hk, holder, hh, request, hr, attrs, ha, signature, presented, verified, ?_, t1,
    Std.lt_trans t3 (Std.lt_trans t2 t1)⟩
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) Reference_SSI.deep.sig.equations
  obtain ⟨frame, origin, σ, _, eqn, together⟩ := Theory.action_frame adm.1 added
  change frame ∈ [(Reference_SSI.deep.rules[21].actions[0], Reference_SSI.deep.rules[21].actions),
    (Reference_SSI.deep.rules[24].actions[0], Reference_SSI.deep.rules[24].actions)] at origin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at origin
  rcases origin with rfl | rfl <;> (
    have args := congrArg Fact.args eqn
    have act := together Reference_SSI.deep.rules[21].actions[1]
      (by first | exact .tail _ (.head _) | decide)
    change tr.actionOccursAt ⟨"CredentialPresentedInSession", false, _⟩ presented at act
    change tr.actionOccursAt ⟨"CredentialPresentedInSession", false,
      [cls pid, cls holder, cls v, cls request, cls scred, cls attrs]⟩ presented
    exact (congrArg (fun xs => tr.actionOccursAt ⟨"CredentialPresentedInSession", false, xs⟩ presented) args).mp act)

#tamarin_check_axioms CS39_5_accepted_credential_is_cryptographically_valid.proof
end Reference_SSI

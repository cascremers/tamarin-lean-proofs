import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.ConfiguredIdentityProvider

namespace SAML_signed_norelaystate_weakid.executable_honest_s_corrupt_c_i
open Tamarin.Semantics GroundExecution ConfiguredIdentityProvider
set_option maxRecDepth 32768

private abbrev T := SAML_signed_norelaystate_weakid_Executables.deep

theorem proof : SAML_signed_norelaystate_weakid.executable_honest_s_corrupt_c_i := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  let finishClient : Value T.sig := .pub "FinishClient"
  let service : Value T.sig := .pub "Service"
  let idp : Value T.sig := .pub "Identity"
  exact ⟨finishClient.term, finishClient.built, service.term, service.built, idp.term, idp.built, 126, 16, 12,
    ⟨⟨⟨126, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨16, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩, ⟨12, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩⟩

#tamarin_check_axioms proof

end SAML_signed_norelaystate_weakid.executable_honest_s_corrupt_c_i

import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.FinishLabels

namespace SAML_signed_norelaystate_weakid.executable_honest_s_corrupt_c
open Tamarin.Semantics GroundExecution FinishLabels
set_option maxRecDepth 16384

theorem proof : SAML_signed_norelaystate_weakid.executable_honest_s_corrupt_c := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m87.term, m87.built, m0.term, m0.built, m6.term, m6.built, 78, 85, 18,
    ⟨⟨⟨78, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨85, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩, ⟨18, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩⟩

#tamarin_check_axioms proof

end SAML_signed_norelaystate_weakid.executable_honest_s_corrupt_c

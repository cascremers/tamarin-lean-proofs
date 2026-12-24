import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.Theory
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.Theory
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.SPIdP.Theory

namespace SamlClientSP
open Tamarin.Semantics

/-- The helper and Client–SP runs have exactly the two shared restrictions. -/
abbrev commonTheory := SAML_signed_norelaystate_weakid_ClientSP.deep

theorem ofExecutables {tr : Trace FV PV commonTheory.sig.equations}
    (adm : SAML_signed_norelaystate_weakid_Executables.deep.IsAdmissibleTrace tr) :
    commonTheory.IsAdmissibleTrace tr :=
  ⟨adm.1, fun ρ h => adm.2 ρ (List.mem_of_mem_take (i := 2) h)⟩

theorem ofSPIdP {tr : Trace FV PV commonTheory.sig.equations}
    (adm : SAML_signed_norelaystate_weakid_SPIdP.deep.IsAdmissibleTrace tr) :
    commonTheory.IsAdmissibleTrace tr :=
  ⟨adm.1, fun ρ h => adm.2 ρ (List.mem_of_mem_take (i := 2) h)⟩

end SamlClientSP

/- Each source lemma below belongs to the run that selected it. -/
namespace SAML_signed_norelaystate_weakid

export SAML_signed_norelaystate_weakid_Executables (
  executable executable_honest_all executable_honest_c_corrupt_s executable_honest_c_corrupt_i
  executable_honest_c_corrupt_i_s executable_honest_s_corrupt_c executable_honest_s_corrupt_c_i
  executable_honest_i_corrupt_c executable_honest_i_corrupt_s executable_honest_i_corrupt_s_c)

export SAML_signed_norelaystate_weakid_SPIdP (
  sec_SP_IdP_Weak_Agreement sec_SP_IdP_Weak_Agreement_Strong sec_SP_IdP_Non_Injective_Agreement
  sec_SP_IdP_Non_Injective_Agreement_Strong sec_SP_IdP_Authentication_Freshness
  sec_SP_IdP_Authentication_Freshness_Strong sec_SP_IdP_Assertion_Secrecy
  sec_SP_IdP_Assertion_Secrecy_Strong sec_IdP_SP_Non_Injective_Pre_Agreement
  sec_IdP_SP_Weak_Agreement sec_IdP_SP_Non_Injective_Agreement sec_IdP_SP_Injective_Agreement
  sec_IdP_SP_Assertion_Secrecy)

export SAML_signed_norelaystate_weakid_ClientSP (
  https_typing helper_Either_Honest_or_Compromised_Client helper_Either_Honest_or_Compromised_SP
  helper_Either_Honest_or_Compromised_IdP helper_tls_Sends_as_Server_Only_if_Compromised
  helper_tls_Cannot_Send_As_Honest_Server_2 sec_Client_Resource_Authenticity
  sec_Client_Resource_Authenticity_Strong sec_Client_Registered_Resource_Secrecy
  sec_Client_Registered_Resource_Secrecy_Strong sec_Client_Resource_Secrecy
  sec_Client_Resource_Secrecy_Strong sec_Client_Resource_Freshness
  sec_Client_SP_Non_Injective_Agreement sec_Client_SP_Non_Injective_Agreement_Strong
  sec_Client_SP_Injective_Agreement sec_Client_SP_Injective_Agreement_Strong
  sec_SP_Client_Resource_Secrecy sec_SP_Client_Resource_Secrecy_Strong
  sec_SP_Client_Non_Injective_Agreement sec_SP_Client_Non_Injective_Agreement_Strong)

end SAML_signed_norelaystate_weakid

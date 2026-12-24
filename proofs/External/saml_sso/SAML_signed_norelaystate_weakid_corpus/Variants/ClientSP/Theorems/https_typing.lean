import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.https_typing
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SAML_signed_norelaystate_weakid_ClientSP.https_typing` of `corpus-large/saml-sso/SAML_signed_norelaystate_weakid_corpus+ClientSP.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.saml_sso.SAML_signed_norelaystate_weakid_corpus_ClientSP.https_typing.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SAML_signed_norelaystate_weakid_ClientSP.deep _root_.SAML_signed_norelaystate_weakid_ClientSP.https_typing.deep :=
  SAML_signed_norelaystate_weakid_ClientSP.https_typing.proof
#semantics_holds_axioms TamarinProofs.Large.saml_sso.SAML_signed_norelaystate_weakid_corpus_ClientSP.https_typing.holds via SAML_signed_norelaystate_weakid_ClientSP.https_typing.proof

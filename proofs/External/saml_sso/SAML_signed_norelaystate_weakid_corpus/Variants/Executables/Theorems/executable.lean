import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SAML_signed_norelaystate_weakid_Executables.executable` of `corpus-large/saml-sso/SAML_signed_norelaystate_weakid_corpus+Executables.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.saml_sso.SAML_signed_norelaystate_weakid_corpus_Executables.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SAML_signed_norelaystate_weakid_Executables.deep _root_.SAML_signed_norelaystate_weakid_Executables.executable.deep :=
  SAML_signed_norelaystate_weakid.executable.proof
#semantics_holds_axioms TamarinProofs.Large.saml_sso.SAML_signed_norelaystate_weakid_corpus_Executables.executable.holds via SAML_signed_norelaystate_weakid.executable.proof

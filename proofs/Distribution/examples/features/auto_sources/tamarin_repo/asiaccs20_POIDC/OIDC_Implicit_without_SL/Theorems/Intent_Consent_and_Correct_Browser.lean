import Distribution.examples.features.auto_sources.tamarin_repo.asiaccs20_POIDC.OIDC_Implicit_without_SL.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OIDC_Implicit.Intent_Consent_and_Correct_Browser` of `examples/features/auto-sources/tamarin-repo/asiaccs20-POIDC/OIDC_Implicit-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.asiaccs20_POIDC.OIDC_Implicit_without_SL.Intent_Consent_and_Correct_Browser.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OIDC_Implicit.deep _root_.OIDC_Implicit.Intent_Consent_and_Correct_Browser.deep :=
  OIDC_Implicit.Intent_Consent_and_Correct_Browser_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.asiaccs20_POIDC.OIDC_Implicit_without_SL.Intent_Consent_and_Correct_Browser.holds via OIDC_Implicit.Intent_Consent_and_Correct_Browser_proof

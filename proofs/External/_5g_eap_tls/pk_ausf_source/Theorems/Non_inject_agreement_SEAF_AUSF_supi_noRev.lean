import External._5g_eap_tls.pk_ausf_source.Non_inject_agreement_SEAF_AUSF_supi_noRev
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_EAP_TLS.Non_inject_agreement_SEAF_AUSF_supi_noRev` of `corpus-large/5g-eap-tls/pk_ausf_source.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large._5g_eap_tls.pk_ausf_source.Non_inject_agreement_SEAF_AUSF_supi_noRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_EAP_TLS».deep _root_.«5G_EAP_TLS».Non_inject_agreement_SEAF_AUSF_supi_noRev.deep :=
  «5G_EAP_TLS».Non_inject_agreement_SEAF_AUSF_supi_noRev.proof
#semantics_holds_axioms TamarinProofs.Large._5g_eap_tls.pk_ausf_source.Non_inject_agreement_SEAF_AUSF_supi_noRev.holds via «5G_EAP_TLS».Non_inject_agreement_SEAF_AUSF_supi_noRev.proof

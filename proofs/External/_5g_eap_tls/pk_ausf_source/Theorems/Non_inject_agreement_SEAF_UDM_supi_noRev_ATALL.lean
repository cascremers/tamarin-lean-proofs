import External._5g_eap_tls.pk_ausf_source.Non_inject_agreement_SEAF_UDM_supi_noRev_ATALL
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_EAP_TLS.Non_inject_agreement_SEAF_UDM_supi_noRev_ATALL` of `corpus-large/5g-eap-tls/pk_ausf_source.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large._5g_eap_tls.pk_ausf_source.Non_inject_agreement_SEAF_UDM_supi_noRev_ATALL.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_EAP_TLS».deep _root_.«5G_EAP_TLS».Non_inject_agreement_SEAF_UDM_supi_noRev_ATALL.deep :=
  «5G_EAP_TLS».Non_inject_agreement_SEAF_UDM_supi_noRev_ATALL.refutation
#semantics_holds_axioms TamarinProofs.Large._5g_eap_tls.pk_ausf_source.Non_inject_agreement_SEAF_UDM_supi_noRev_ATALL.fails via «5G_EAP_TLS».Non_inject_agreement_SEAF_UDM_supi_noRev_ATALL.refutation

import External._5g_eap_tls.pk_ausf_source.Weak_agreement_SEAF_AUSF_noRev
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_EAP_TLS.Weak_agreement_SEAF_AUSF_noRev` of `corpus-large/5g-eap-tls/pk_ausf_source.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large._5g_eap_tls.pk_ausf_source.Weak_agreement_SEAF_AUSF_noRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_EAP_TLS».deep _root_.«5G_EAP_TLS».Weak_agreement_SEAF_AUSF_noRev.deep :=
  «5G_EAP_TLS».Weak_agreement_SEAF_AUSF_noRev.proof
#semantics_holds_axioms TamarinProofs.Large._5g_eap_tls.pk_ausf_source.Weak_agreement_SEAF_AUSF_noRev.holds via «5G_EAP_TLS».Weak_agreement_SEAF_AUSF_noRev.proof

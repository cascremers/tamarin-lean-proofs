import External._5g_eap_tls.pk_ausf_source.Replay.executability_honest
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_EAP_TLS.executability_honest` of `corpus-large/5g-eap-tls/pk_ausf_source.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large._5g_eap_tls.pk_ausf_source.executability_honest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_EAP_TLS».deep _root_.«5G_EAP_TLS».executability_honest.deep :=
  «5G_EAP_TLS».Replay.proof
#semantics_holds_axioms TamarinProofs.Large._5g_eap_tls.pk_ausf_source.executability_honest.holds via «5G_EAP_TLS».Replay.proof

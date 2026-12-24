import External.mpinspector_gcp.gcptamarin.secrecy_serv_PublishPayload
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.secrecy_serv_PublishPayload` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_serv_PublishPayload.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.secrecy_serv_PublishPayload.deep :=
  GCPIOT.secrecy_serv_PublishPayload.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_serv_PublishPayload.fails via GCPIOT.secrecy_serv_PublishPayload.refutation

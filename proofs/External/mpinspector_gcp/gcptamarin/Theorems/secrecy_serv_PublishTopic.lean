import External.mpinspector_gcp.gcptamarin.secrecy_serv_PublishTopic
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.secrecy_serv_PublishTopic` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_serv_PublishTopic.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.secrecy_serv_PublishTopic.deep :=
  GCPIOT.secrecy_serv_PublishTopic.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_serv_PublishTopic.fails via GCPIOT.secrecy_serv_PublishTopic.refutation

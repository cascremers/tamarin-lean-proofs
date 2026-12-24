import External.mpinspector_gcp.gcptamarin.secrecy_dev_PublishTopic
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.secrecy_dev_PublishTopic` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_dev_PublishTopic.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.secrecy_dev_PublishTopic.deep :=
  GCPIOT.secrecy_dev_PublishTopic.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_dev_PublishTopic.fails via GCPIOT.secrecy_dev_PublishTopic.refutation

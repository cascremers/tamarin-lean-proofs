import External.mpinspector_gcp.gcptamarin.secrecy_dev_SubscribeTopic
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.secrecy_dev_SubscribeTopic` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_dev_SubscribeTopic.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.secrecy_dev_SubscribeTopic.deep :=
  GCPIOT.secrecy_dev_SubscribeTopic.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_dev_SubscribeTopic.fails via GCPIOT.secrecy_dev_SubscribeTopic.refutation

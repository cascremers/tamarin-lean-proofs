import External.mpinspector_gcp.gcptamarin.aliveness_serv_dev_SUBSCRIBE
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.aliveness_serv_dev_SUBSCRIBE` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.aliveness_serv_dev_SUBSCRIBE.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.aliveness_serv_dev_SUBSCRIBE.deep :=
  GCPIOT.aliveness_serv_dev_SUBSCRIBE.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.aliveness_serv_dev_SUBSCRIBE.fails via GCPIOT.aliveness_serv_dev_SUBSCRIBE.refutation

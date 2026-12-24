import External.mpinspector_gcp.gcptamarin.aliveness_serv_dev_devId_CONNECT
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.aliveness_serv_dev_devId_CONNECT` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.aliveness_serv_dev_devId_CONNECT.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.aliveness_serv_dev_devId_CONNECT.deep :=
  GCPIOT.aliveness_serv_dev_devId_CONNECT.proof
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.aliveness_serv_dev_devId_CONNECT.holds via GCPIOT.aliveness_serv_dev_devId_CONNECT.proof

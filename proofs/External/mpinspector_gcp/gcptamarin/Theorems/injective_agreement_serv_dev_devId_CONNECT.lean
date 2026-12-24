import External.mpinspector_gcp.gcptamarin.injective_agreement_serv_dev_devId_CONNECT
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.injective_agreement_serv_dev_devId_CONNECT` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.injective_agreement_serv_dev_devId_CONNECT.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.injective_agreement_serv_dev_devId_CONNECT.deep :=
  GCPIOT.injective_agreement_serv_dev_devId_CONNECT.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.injective_agreement_serv_dev_devId_CONNECT.fails via GCPIOT.injective_agreement_serv_dev_devId_CONNECT.refutation

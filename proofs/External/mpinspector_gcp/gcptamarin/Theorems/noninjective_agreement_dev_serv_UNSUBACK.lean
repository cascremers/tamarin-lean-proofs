import External.mpinspector_gcp.gcptamarin.noninjective_agreement_dev_serv_UNSUBACK
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.noninjective_agreement_dev_serv_UNSUBACK` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.noninjective_agreement_dev_serv_UNSUBACK.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.noninjective_agreement_dev_serv_UNSUBACK.deep :=
  GCPIOT.noninjective_agreement_dev_serv_UNSUBACK.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.noninjective_agreement_dev_serv_UNSUBACK.fails via GCPIOT.noninjective_agreement_dev_serv_UNSUBACK.refutation

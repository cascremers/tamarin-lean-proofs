import External.mpinspector_gcp.gcptamarin.noninjective_agreement_serv_dev_UNSUBSCRIBE
import TamarinDyLean.SemanticsHolds

/-- `GCPIOT.noninjective_agreement_serv_dev_UNSUBSCRIBE` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.noninjective_agreement_serv_dev_UNSUBSCRIBE.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.noninjective_agreement_serv_dev_UNSUBSCRIBE.deep :=
  GCPIOT.noninjective_agreement_serv_dev_UNSUBSCRIBE.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.noninjective_agreement_serv_dev_UNSUBSCRIBE.fails via GCPIOT.noninjective_agreement_serv_dev_UNSUBSCRIBE.refutation

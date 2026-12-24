import External.mpinspector_gcp.gcptamarin.injective_agreement_serv_dev_PUBLISH
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.injective_agreement_serv_dev_PUBLISH` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.injective_agreement_serv_dev_PUBLISH.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.injective_agreement_serv_dev_PUBLISH.deep :=
  GCPIOT.injective_agreement_serv_dev_PUBLISH.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.injective_agreement_serv_dev_PUBLISH.fails via GCPIOT.injective_agreement_serv_dev_PUBLISH.refutation

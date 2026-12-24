import External.mpinspector_gcp.gcptamarin.Replay.noninjective_agreement_serv_dev_DISCONNECT
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.noninjective_agreement_serv_dev_DISCONNECT` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.noninjective_agreement_serv_dev_DISCONNECT.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.noninjective_agreement_serv_dev_DISCONNECT.deep :=
  GCPIOT.Replay.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.noninjective_agreement_serv_dev_DISCONNECT.fails via GCPIOT.Replay.refutation

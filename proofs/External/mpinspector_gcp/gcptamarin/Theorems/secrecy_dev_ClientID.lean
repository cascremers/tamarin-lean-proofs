import External.mpinspector_gcp.gcptamarin.Replay.secrecy_dev_ClientID
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.secrecy_dev_ClientID` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_dev_ClientID.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.secrecy_dev_ClientID.deep :=
  GCPIOT.Replay.refutation
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_dev_ClientID.fails via GCPIOT.Replay.refutation

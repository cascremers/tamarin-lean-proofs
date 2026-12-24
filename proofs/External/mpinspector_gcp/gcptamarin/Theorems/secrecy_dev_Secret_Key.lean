import External.mpinspector_gcp.gcptamarin.secrecy_dev_Secret_Key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.secrecy_dev_Secret_Key` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_dev_Secret_Key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.secrecy_dev_Secret_Key.deep :=
  GCPIOT.secrecy_dev_Secret_Key.proof
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.secrecy_dev_Secret_Key.holds via GCPIOT.secrecy_dev_Secret_Key.proof

import External.mpinspector_gcp.gcptamarin.serv_conn_loop_a
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GCPIOT.serv_conn_loop_a` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.serv_conn_loop_a.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.serv_conn_loop_a.deep :=
  GCPIOT.serv_conn_loop_a.proof
#semantics_holds_axioms TamarinProofs.Large.mpinspector_gcp.gcptamarin.serv_conn_loop_a.holds via GCPIOT.serv_conn_loop_a.proof

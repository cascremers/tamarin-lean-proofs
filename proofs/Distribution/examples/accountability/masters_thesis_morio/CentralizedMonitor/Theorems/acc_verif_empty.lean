import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.MonitorEmptyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CentralizedMonitor.acc_verif_empty` of `examples/accountability/masters-thesis-morio/CentralizedMonitor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.acc_verif_empty.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CentralizedMonitor.deep _root_.CentralizedMonitor.acc_verif_empty.deep :=
  CentralizedMonitor.acc_verif_empty_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.acc_verif_empty.holds via CentralizedMonitor.acc_verif_empty_proof

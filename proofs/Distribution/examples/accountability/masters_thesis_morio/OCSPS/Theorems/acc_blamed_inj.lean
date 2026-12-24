import Distribution.examples.accountability.masters_thesis_morio.OCSPS.SapicROCSPSProofs
import Distribution.examples.accountability.masters_thesis_morio.OCSPS.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OCSPS.acc_blamed_inj` of `examples/accountability/masters-thesis-morio/OCSPS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.OCSPS.acc_blamed_inj.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OCSPS.deep _root_.OCSPS.acc_blamed_inj.deep :=
  OCSPS.acc_blamed_inj.semantics_iff.2 OCSPS.acc_blamed_inj_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.OCSPS.acc_blamed_inj.holds via OCSPS.acc_blamed_inj_proof

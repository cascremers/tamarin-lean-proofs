import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OCSPSAccountabilitySufficientProofs
import Distribution.examples.accountability.masters_thesis_morio.OCSPS.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OCSPS.acc_blamed_suff` of `examples/accountability/masters-thesis-morio/OCSPS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.OCSPS.acc_blamed_suff.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OCSPS.deep _root_.OCSPS.acc_blamed_suff.deep :=
  OCSPS.acc_blamed_suff.semantics_iff.2 OCSPS.Replay.acc_blamed_suff_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.OCSPS.acc_blamed_suff.holds via OCSPS.Replay.acc_blamed_suff_proof

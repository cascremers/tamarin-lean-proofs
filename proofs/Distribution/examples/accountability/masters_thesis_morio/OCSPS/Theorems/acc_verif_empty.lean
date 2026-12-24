import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OCSPSEmptyVerdictProofs
import Distribution.examples.accountability.masters_thesis_morio.OCSPS.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OCSPS.acc_verif_empty` of `examples/accountability/masters-thesis-morio/OCSPS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.OCSPS.acc_verif_empty.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OCSPS.deep _root_.OCSPS.acc_verif_empty.deep :=
  OCSPS.acc_verif_empty.semantics_iff.2 OCSPS.acc_verif_empty_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.OCSPS.acc_verif_empty.holds via OCSPS.acc_verif_empty_proof

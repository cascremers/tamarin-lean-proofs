import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OCSPSNonemptyVerdictProofs
import Generated.Correspondence.Distribution.examples.accountability.masters_thesis_morio.OCSPS.Theory
import TamarinDyLean.SemanticsHolds

/-- `OCSPS.acc_blamed_verif_nonempty` of `examples/accountability/masters-thesis-morio/OCSPS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.OCSPS.acc_blamed_verif_nonempty.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OCSPS.deep _root_.OCSPS.acc_blamed_verif_nonempty.deep :=
  OCSPS.acc_blamed_verif_nonempty.semantics_iff.2 OCSPS.acc_blamed_verif_nonempty_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.OCSPS.acc_blamed_verif_nonempty.holds via OCSPS.acc_blamed_verif_nonempty_proof

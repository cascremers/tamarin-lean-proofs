import Distribution.examples.sapic.fast.statVerifLeftRight.stateverif_left_right.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.statVerifLeftRight.stateverif_left_right.Theory
import TamarinDyLean.SemanticsHolds

/-- `StatVerifSecurityDevice.secrecy` of `examples/sapic/fast/statVerifLeftRight/stateverif_left_right.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.statVerifLeftRight.stateverif_left_right.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.StatVerifSecurityDevice.deep _root_.StatVerifSecurityDevice.secrecy.deep :=
  StatVerifSecurityDevice.secrecy.semantics_iff.2 StatVerifSecurityDevice.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.statVerifLeftRight.stateverif_left_right.secrecy.holds via StatVerifSecurityDevice.secrecy_proof

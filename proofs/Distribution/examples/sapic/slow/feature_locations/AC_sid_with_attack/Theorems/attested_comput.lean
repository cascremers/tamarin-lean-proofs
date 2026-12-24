import Distribution.examples.sapic.slow.feature_locations.AC_sid_with_attack.Replay.attested_comput
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AC_sid.attested_comput` of `examples/sapic/slow/feature-locations/AC_sid_with_attack.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.slow.feature_locations.AC_sid_with_attack.attested_comput.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AC_sid.deep _root_.AC_sid.attested_comput.deep :=
  AC_sid.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.slow.feature_locations.AC_sid_with_attack.attested_comput.holds via AC_sid.Replay.proof

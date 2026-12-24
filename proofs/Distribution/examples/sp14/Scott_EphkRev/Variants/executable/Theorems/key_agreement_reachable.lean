import Distribution.examples.sp14.Scott_EphkRev.Variants.executable.Replay.key_agreement_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Scott_EphkRev_executable.key_agreement_reachable` of `examples/sp14/Scott_EphkRev+executable.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.Scott_EphkRev_executable.key_agreement_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Scott_EphkRev_executable.deep _root_.Scott_EphkRev_executable.key_agreement_reachable.deep :=
  Scott_EphkRev_executable.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.Scott_EphkRev_executable.key_agreement_reachable.holds via Scott_EphkRev_executable.Replay.proof

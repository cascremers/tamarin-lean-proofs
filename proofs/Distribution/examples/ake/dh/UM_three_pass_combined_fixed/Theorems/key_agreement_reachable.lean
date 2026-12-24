import Distribution.examples.ake.dh.UM_three_pass_combined_fixed.Replay.key_agreement_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_three_pass_combined.key_agreement_reachable` of `examples/ake/dh/UM_three_pass_combined_fixed.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.dh.UM_three_pass_combined_fixed.key_agreement_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_three_pass_combined.deep _root_.UM_three_pass_combined.key_agreement_reachable.deep :=
  UM_three_pass_combined.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.dh.UM_three_pass_combined_fixed.key_agreement_reachable.holds via UM_three_pass_combined.Replay.proof

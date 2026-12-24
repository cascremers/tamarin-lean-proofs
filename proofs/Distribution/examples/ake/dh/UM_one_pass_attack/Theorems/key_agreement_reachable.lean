import Distribution.examples.ake.dh.UM_one_pass_attack.Replay.key_agreement_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_one_pass_attack.key_agreement_reachable` of `examples/ake/dh/UM_one_pass_attack.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.dh.UM_one_pass_attack.key_agreement_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_one_pass_attack.deep _root_.UM_one_pass_attack.key_agreement_reachable.deep :=
  UM_one_pass_attack.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.dh.UM_one_pass_attack.key_agreement_reachable.holds via UM_one_pass_attack.Replay.proof

import Distribution.examples.ake.dh.UM_one_pass_attack.Replay.CK_secure
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_one_pass_attack.CK_secure` of `examples/ake/dh/UM_one_pass_attack.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.dh.UM_one_pass_attack.CK_secure.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_one_pass_attack.deep _root_.UM_one_pass_attack.CK_secure.deep :=
  UM_one_pass_attack.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.dh.UM_one_pass_attack.CK_secure.fails via UM_one_pass_attack.Replay.refutation

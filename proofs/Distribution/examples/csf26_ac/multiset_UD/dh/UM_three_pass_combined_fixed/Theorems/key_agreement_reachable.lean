import Distribution.examples.csf26_ac.multiset_UD.dh.UM_three_pass_combined_fixed.Replay.key_agreement_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_three_pass_combined_fixed.key_agreement_reachable` of `examples/csf26-ac/multiset-UD/dh/UM_three_pass_combined_fixed.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.dh.UM_three_pass_combined_fixed.key_agreement_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_three_pass_combined_fixed.deep _root_.UM_three_pass_combined_fixed.key_agreement_reachable.deep :=
  UM_three_pass_combined_fixed.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.dh.UM_three_pass_combined_fixed.key_agreement_reachable.holds via UM_three_pass_combined_fixed.Replay.proof

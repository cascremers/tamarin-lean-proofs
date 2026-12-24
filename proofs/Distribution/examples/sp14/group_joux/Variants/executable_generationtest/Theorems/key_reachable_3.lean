import Distribution.examples.sp14.group_joux.Variants.executable_generationtest.GroupJouxReachable3Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `group_joux_executable_generationtest.key_reachable_3` of `examples/sp14/group_joux+executable+generationtest.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.group_joux_executable_generationtest.key_reachable_3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.group_joux_executable_generationtest.deep _root_.group_joux_executable_generationtest.key_reachable_3.deep :=
  group_joux_executable_generationtest.Replay.key_reachable_3_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.group_joux_executable_generationtest.key_reachable_3.holds via group_joux_executable_generationtest.Replay.key_reachable_3_proof

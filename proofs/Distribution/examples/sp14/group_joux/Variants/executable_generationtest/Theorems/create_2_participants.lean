import Distribution.examples.sp14.group_joux.Variants.executable_generationtest.Replay.create_2_participants
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `group_joux_executable_generationtest.create_2_participants` of `examples/sp14/group_joux+executable+generationtest.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.group_joux_executable_generationtest.create_2_participants.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.group_joux_executable_generationtest.deep _root_.group_joux_executable_generationtest.create_2_participants.deep :=
  group_joux_executable_generationtest.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.group_joux_executable_generationtest.create_2_participants.holds via group_joux_executable_generationtest.Replay.proof

import Distribution.examples.loops.Typing_and_Destructors.Replay.Public_part_public
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Typing_and_Destructors.Public_part_public` of `examples/loops/Typing_and_Destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Typing_and_Destructors.Public_part_public.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Typing_and_Destructors.deep _root_.Typing_and_Destructors.Public_part_public.deep :=
  Typing_and_Destructors.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Typing_and_Destructors.Public_part_public.holds via Typing_and_Destructors.Replay.proof

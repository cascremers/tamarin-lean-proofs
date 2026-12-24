import Distribution.examples.experiments.Pattern_matching_and_destructors.Replay.Public_part_public
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Pattern_matching_and_Destructors.Public_part_public` of `examples/experiments/Pattern_matching_and_destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.Pattern_matching_and_destructors.Public_part_public.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Pattern_matching_and_Destructors.deep _root_.Pattern_matching_and_Destructors.Public_part_public.deep :=
  Pattern_matching_and_Destructors.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.Pattern_matching_and_destructors.Public_part_public.holds via Pattern_matching_and_Destructors.Replay.proof

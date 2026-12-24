import Distribution.examples.features.auto_sources.tamarin_repo.loops.Minimal_Typing_Example_without_SL.Replay.Public_part_public
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Minimal_Typing_Example.Public_part_public` of `examples/features/auto-sources/tamarin-repo/loops/Minimal_Typing_Example-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.Minimal_Typing_Example_without_SL.Public_part_public.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Minimal_Typing_Example.deep _root_.Minimal_Typing_Example.Public_part_public.deep :=
  Minimal_Typing_Example.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.Minimal_Typing_Example_without_SL.Public_part_public.holds via Minimal_Typing_Example.Replay.proof

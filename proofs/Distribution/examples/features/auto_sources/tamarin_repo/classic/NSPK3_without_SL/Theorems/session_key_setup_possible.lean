import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.Replay.session_key_setup_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSPK3.session_key_setup_possible` of `examples/features/auto-sources/tamarin-repo/classic/NSPK3-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.session_key_setup_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSPK3.deep _root_.NSPK3.session_key_setup_possible.deep :=
  NSPK3.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.session_key_setup_possible.holds via NSPK3.Replay.proof

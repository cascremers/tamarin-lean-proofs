import Distribution.examples.features.auto_sources.tamarin_repo.sapic.NSL.nsl_no_as_untagged_without_SL.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.sapic.NSL.nsl_no_as_untagged_without_SL.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NeedhamSchroeder.secrecy` of `examples/features/auto-sources/tamarin-repo/sapic/NSL/nsl-no_as-untagged-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.sapic.NSL.nsl_no_as_untagged_without_SL.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NeedhamSchroeder.deep _root_.NeedhamSchroeder.secrecy.deep :=
  NeedhamSchroeder.secrecy.semantics_iff.2 NeedhamSchroeder.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.sapic.NSL.nsl_no_as_untagged_without_SL.secrecy.holds via NeedhamSchroeder.secrecy_proof

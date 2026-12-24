import Distribution.examples.features.auto_sources.tamarin_repo.sapic.NSL.nsl_no_as_untagged.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.sapic.NSL.nsl_no_as_untagged.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NeedhamSchroeder.secrecy` of `examples/features/auto-sources/tamarin-repo/sapic/NSL/nsl-no_as-untagged.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.sapic.NSL.nsl_no_as_untagged.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NeedhamSchroeder.deep _root_.NeedhamSchroeder.secrecy.deep :=
  NeedhamSchroeder.secrecy.semantics_iff.2 NeedhamSchroeder.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.sapic.NSL.nsl_no_as_untagged.secrecy.holds via NeedhamSchroeder.secrecy_proof

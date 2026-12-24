import Distribution.examples.features.auto_sources.tamarin_repo.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device_without_SL.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device_without_SL.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `StatVerif_Security_Device.secrecy` of `examples/features/auto-sources/tamarin-repo/related_work/StatVerif_ARR_CSF11/StatVerif_Security_Device-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device_without_SL.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.StatVerif_Security_Device.deep _root_.StatVerif_Security_Device.secrecy.deep :=
  StatVerif_Security_Device.secrecy.semantics_iff.2 StatVerif_Security_Device.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device_without_SL.secrecy.holds via StatVerif_Security_Device.secrecy_proof

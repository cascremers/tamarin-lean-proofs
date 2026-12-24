import Distribution.examples.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device.Proofs
import Distribution.examples.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `StatVerif_Security_Device.secrecy` of `examples/features/auto-sources/tamarin-repo/related_work/StatVerif_ARR_CSF11/StatVerif_Security_Device.spthy`, `examples/related_work/StatVerif_ARR_CSF11/StatVerif_Security_Device.spthy` holds in Tamarin's trace semantics. -/
theorem StatVerif_Security_Device.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV StatVerif_Security_Device.deep StatVerif_Security_Device.secrecy.deep :=
  StatVerif_Security_Device.secrecy.semantics_iff.2 StatVerif_Security_Device.secrecy_proof
#semantics_holds_axioms StatVerif_Security_Device.secrecy.holds via StatVerif_Security_Device.secrecy_proof

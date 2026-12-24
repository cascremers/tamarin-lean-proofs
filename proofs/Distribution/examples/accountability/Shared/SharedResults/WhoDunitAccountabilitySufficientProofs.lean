import Distribution.examples.accountability.Shared.WhoDunitAccountabilitySufficientProofs
import Distribution.examples.accountability.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.accountability.Shared.WhoDunitAccountabilitySufficientProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `WhoDunit.acc_blamed_suff` of `examples/accountability/csf21-acc-unbounded/previous/whodunit.spthy`, `examples/accountability/masters-thesis-morio/WhoDunit.spthy` holds in Tamarin's trace semantics. -/
theorem WhoDunit.acc_blamed_suff.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV WhoDunit.deep WhoDunit.acc_blamed_suff.deep :=
  WhoDunit.acc_blamed_suff.semantics_iff.2 WhoDunit.Replay.acc_blamed_suff_proof
#semantics_holds_axioms WhoDunit.acc_blamed_suff.holds via WhoDunit.Replay.acc_blamed_suff_proof

import Distribution.examples.accountability.Shared.WhoDunitAccountabilityUniquenessProofs
import Distribution.examples.accountability.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.accountability.Shared.WhoDunitAccountabilityUniquenessProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `WhoDunit.acc_blamed_uniq` of `examples/accountability/csf21-acc-unbounded/previous/whodunit.spthy`, `examples/accountability/masters-thesis-morio/WhoDunit.spthy` holds in Tamarin's trace semantics. -/
theorem WhoDunit.acc_blamed_uniq.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV WhoDunit.deep WhoDunit.acc_blamed_uniq.deep :=
  WhoDunit.acc_blamed_uniq.semantics_iff.2 WhoDunit.acc_blamed_uniq_proof
#semantics_holds_axioms WhoDunit.acc_blamed_uniq.holds via WhoDunit.acc_blamed_uniq_proof

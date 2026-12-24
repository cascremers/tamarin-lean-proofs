import Distribution.examples.accountability.Shared.BeyondWhoDunitProofs
import Distribution.examples.accountability.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.accountability.Shared.BeyondWhoDunitProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `WhoDunit.acc_blamed_verif_nonempty` of `examples/accountability/csf21-acc-unbounded/previous/whodunit.spthy`, `examples/accountability/masters-thesis-morio/WhoDunit.spthy` holds in Tamarin's trace semantics. -/
theorem WhoDunit.acc_blamed_verif_nonempty.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV WhoDunit.deep WhoDunit.acc_blamed_verif_nonempty.deep :=
  WhoDunit.acc_blamed_verif_nonempty.semantics_iff.2 WhoDunit.acc_blamed_verif_nonempty_proof
#semantics_holds_axioms WhoDunit.acc_blamed_verif_nonempty.holds via WhoDunit.acc_blamed_verif_nonempty_proof

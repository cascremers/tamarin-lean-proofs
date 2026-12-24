import Distribution.manual.code.InductionExample.Proofs
import Distribution.manual.code.InductionExample.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `InductionExample.AlwaysStarts` of `manual/code/InductionExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.InductionExample.AlwaysStarts.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InductionExample.deep _root_.InductionExample.AlwaysStarts.deep :=
  InductionExample.AlwaysStarts.semantics_iff.2 InductionExample.AlwaysStarts_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.InductionExample.AlwaysStarts.holds via InductionExample.AlwaysStarts_proof

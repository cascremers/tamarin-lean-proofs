import Distribution.manual.code.InductionExample.Proofs
import Distribution.manual.code.InductionExample.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `InductionExample.AlwaysStartsWhenEnds` of `manual/code/InductionExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.InductionExample.AlwaysStartsWhenEnds.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InductionExample.deep _root_.InductionExample.AlwaysStartsWhenEnds.deep :=
  InductionExample.AlwaysStartsWhenEnds.semantics_iff.2 InductionExample.AlwaysStartsWhenEnds_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.InductionExample.AlwaysStartsWhenEnds.holds via InductionExample.AlwaysStartsWhenEnds_proof

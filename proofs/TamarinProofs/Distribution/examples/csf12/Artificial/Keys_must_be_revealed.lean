import Distribution.examples.csf12.Artificial.ArtificialDyLeanProofs
import Generated.Correspondence.Distribution.examples.csf12.Artificial.Theory
import TamarinDyLean.SemanticsHolds

/-- `Artificial.Keys_must_be_revealed` of `examples/csf12/Artificial.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.Artificial.Keys_must_be_revealed.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Artificial.deep _root_.Artificial.Keys_must_be_revealed.deep :=
  Artificial.Keys_must_be_revealed.semantics_iff.2 Artificial.Keys_must_be_revealed_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.Artificial.Keys_must_be_revealed.holds via Artificial.Keys_must_be_revealed_proof

import Distribution.examples.features.xor.CR.Proofs
import Generated.Correspondence.Distribution.examples.features.xor.CR.Theory
import TamarinDyLean.SemanticsHolds

/-- `CR.alive` of `examples/features/xor/CR.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.CR.alive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CR.deep _root_.CR.alive.deep :=
  CR.alive.semantics_iff.2 CR.alive_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.CR.alive.holds via CR.alive_proof

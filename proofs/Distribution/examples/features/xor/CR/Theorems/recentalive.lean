import Distribution.examples.features.xor.CR.Proofs
import Distribution.examples.features.xor.CR.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CR.recentalive` of `examples/features/xor/CR.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.CR.recentalive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CR.deep _root_.CR.recentalive.deep :=
  CR.recentalive.semantics_iff.2 CR.recentalive_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.CR.recentalive.holds via CR.recentalive_proof

import Distribution.examples.sapic.fast.feature_xor.KCL07.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.feature_xor.KCL07.Theory
import TamarinDyLean.SemanticsHolds

/-- `KCL07.recentalive_tag` of `examples/sapic/fast/feature-xor/KCL07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_xor.KCL07.recentalive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KCL07.deep _root_.KCL07.recentalive_tag.deep :=
  KCL07.recentalive_tag.semantics_iff.2 KCL07.recentalive_tag_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_xor.KCL07.recentalive_tag.holds via KCL07.recentalive_tag_proof

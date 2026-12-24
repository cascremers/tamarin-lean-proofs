import Distribution.examples.features.xor.obsolete.KCL07_manualproof.Proofs
import Generated.Correspondence.Distribution.examples.features.xor.obsolete.KCL07_manualproof.Theory
import TamarinDyLean.SemanticsHolds

/-- `KCL07.recentalive_tag` of `examples/features/xor/obsolete/KCL07-manualproof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.obsolete.KCL07_manualproof.recentalive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KCL07.deep _root_.KCL07.recentalive_tag.deep :=
  KCL07.recentalive_tag.semantics_iff.2 KCL07.recentalive_tag_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.obsolete.KCL07_manualproof.recentalive_tag.holds via KCL07.recentalive_tag_proof

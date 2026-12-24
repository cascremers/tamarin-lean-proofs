import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.Jcs19LD07RecentAliveAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07_proof_recentalive_tag_bounded.recentalive_reader` of `examples/jcs19-xor/LD07_proof-recentalive-tag-bounded.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.recentalive_reader.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07_proof_recentalive_tag_bounded.deep _root_.LD07_proof_recentalive_tag_bounded.recentalive_reader.deep :=
  LD07_proof_recentalive_tag_bounded.Attack.recentalive_reader_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.recentalive_reader.fails via LD07_proof_recentalive_tag_bounded.Attack.recentalive_reader_refutation

import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.Jcs19LD07RecentAliveAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07_proof_recentalive_tag_bounded.WA_tag` of `examples/jcs19-xor/LD07_proof-recentalive-tag-bounded.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.WA_tag.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07_proof_recentalive_tag_bounded.deep _root_.LD07_proof_recentalive_tag_bounded.WA_tag.deep :=
  LD07_proof_recentalive_tag_bounded.Attack.WA_tag_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.WA_tag.fails via LD07_proof_recentalive_tag_bounded.Attack.WA_tag_refutation

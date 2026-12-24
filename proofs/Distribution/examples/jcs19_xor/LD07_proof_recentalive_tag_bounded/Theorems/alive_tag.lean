import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.XorLD07RecentaliveTagBoundedAliveProofs
import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07_proof_recentalive_tag_bounded.alive_tag` of `examples/jcs19-xor/LD07_proof-recentalive-tag-bounded.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.alive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07_proof_recentalive_tag_bounded.deep _root_.LD07_proof_recentalive_tag_bounded.alive_tag.deep :=
  LD07_proof_recentalive_tag_bounded.alive_tag.semantics_iff.2 LD07_proof_recentalive_tag_bounded.Alive.alive_tag_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.alive_tag.holds via LD07_proof_recentalive_tag_bounded.Alive.alive_tag_proof

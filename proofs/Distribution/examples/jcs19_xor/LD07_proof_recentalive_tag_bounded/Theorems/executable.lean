import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.Jcs19LD07RecentAliveExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07_proof_recentalive_tag_bounded.executable` of `examples/jcs19-xor/LD07_proof-recentalive-tag-bounded.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07_proof_recentalive_tag_bounded.deep _root_.LD07_proof_recentalive_tag_bounded.executable.deep :=
  LD07_proof_recentalive_tag_bounded.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.executable.holds via LD07_proof_recentalive_tag_bounded.Replay.executable_proof

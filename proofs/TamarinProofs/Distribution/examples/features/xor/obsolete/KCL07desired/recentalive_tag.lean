import Distribution.examples.features.xor.obsolete.KCL07desired.BeyondXorKCL07DesiredProofs
import Generated.Correspondence.Distribution.examples.features.xor.obsolete.KCL07desired.BeyondXorKCL07Desired
import TamarinDyLean.SemanticsHolds

/-- `KCL07desired.recentalive_tag` of `examples/features/xor/obsolete/KCL07desired.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.obsolete.KCL07desired.recentalive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KCL07desired.deep _root_.KCL07desired.recentalive_tag.deep :=
  KCL07desired.recentalive_tag.semantics_iff.2 KCL07desired.recentalive_tag_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.obsolete.KCL07desired.recentalive_tag.holds via KCL07desired.recentalive_tag_proof

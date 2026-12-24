import Distribution.examples.features.xor.OTYT06.FeatureOTYT06RecentTagProofs
import Generated.Correspondence.Distribution.examples.features.xor.OTYT06.Theory
import TamarinDyLean.SemanticsHolds

/-- `OTYT06.recentalive_tag` of `examples/features/xor/OTYT06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.OTYT06.recentalive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.recentalive_tag.deep :=
  OTYT06.recentalive_tag.semantics_iff.2 OTYT06.FeatureAuthentication.recentalive_tag_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.OTYT06.recentalive_tag.holds via OTYT06.FeatureAuthentication.recentalive_tag_proof

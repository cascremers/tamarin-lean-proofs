import Distribution.examples.sapic.fast.feature_inevent_restriction.inevent_restriction_public_channel.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.feature_inevent_restriction.inevent_restriction_public_channel.Theory
import TamarinDyLean.SemanticsHolds

/-- `InEventRestrictionPublicChannel.test` of `examples/sapic/fast/feature-inevent-restriction/inevent-restriction-public-channel.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_inevent_restriction.inevent_restriction_public_channel.test.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InEventRestrictionPublicChannel.deep _root_.InEventRestrictionPublicChannel.test.deep :=
  InEventRestrictionPublicChannel.test.semantics_iff.2 InEventRestrictionPublicChannel.test_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_inevent_restriction.inevent_restriction_public_channel.test.holds via InEventRestrictionPublicChannel.test_proof

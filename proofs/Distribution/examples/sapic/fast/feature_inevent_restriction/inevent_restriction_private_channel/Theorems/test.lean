import Distribution.examples.sapic.fast.feature_inevent_restriction.inevent_restriction_private_channel.Proofs
import Distribution.examples.sapic.fast.feature_inevent_restriction.inevent_restriction_private_channel.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `InEventRestrictionPrivateChannel.test` of `examples/sapic/fast/feature-inevent-restriction/inevent-restriction-private-channel.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_inevent_restriction.inevent_restriction_private_channel.test.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InEventRestrictionPrivateChannel.deep _root_.InEventRestrictionPrivateChannel.test.deep :=
  InEventRestrictionPrivateChannel.test.semantics_iff.2 InEventRestrictionPrivateChannel.test_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_inevent_restriction.inevent_restriction_private_channel.test.holds via InEventRestrictionPrivateChannel.test_proof

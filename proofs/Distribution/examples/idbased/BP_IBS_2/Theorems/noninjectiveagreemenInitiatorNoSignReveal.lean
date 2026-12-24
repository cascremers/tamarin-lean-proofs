import Distribution.examples.idbased.BP_IBS_2.IdBasedIBS2PeerProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_2.noninjectiveagreemenInitiatorNoSignReveal` of `examples/idbased/BP_IBS_2.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_2.noninjectiveagreemenInitiatorNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_2.deep _root_.BP_IBS_2.noninjectiveagreemenInitiatorNoSignReveal.deep :=
  BP_IBS_2.Peer.noninjectiveagreemenInitiatorNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_2.noninjectiveagreemenInitiatorNoSignReveal.fails via BP_IBS_2.Peer.noninjectiveagreemenInitiatorNoSignReveal_refutation

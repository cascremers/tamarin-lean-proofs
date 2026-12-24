import Distribution.examples.idbased.proofs.BP_IBS_2_Full.IdBasedPrintedIBS2PeerProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_2.injectiveagreementInitiatorNoSignReveal` of `examples/idbased/proofs/BP_IBS_2_Full.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_2_Full.injectiveagreementInitiatorNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_2.deep _root_.BP_IBS_2.injectiveagreementInitiatorNoSignReveal.deep :=
  BP_IBS_2.Peer.injectiveagreementInitiatorNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_2_Full.injectiveagreementInitiatorNoSignReveal.fails via BP_IBS_2.Peer.injectiveagreementInitiatorNoSignReveal_refutation

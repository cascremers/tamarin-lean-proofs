import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.Replay.executability_keyConf_honest
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.executability_keyConf_honest` of `examples/ccs18-5G/5G-AKA-bindingChannel/proofs/5G_aka_attack_weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.executability_keyConf_honest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».executability_keyConf_honest.deep :=
  «5G_aka».Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.executability_keyConf_honest.holds via «5G_aka».Replay.proof

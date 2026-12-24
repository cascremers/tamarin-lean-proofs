import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_cleanAttack_injectiveagreement_ue_hss_keyConf_supi_noRev.OtherNetworkAnyUeConfProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.secrecy_ue_supi_keyConf_noRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_cleanAttack_injectiveagreement_ue_hss_keyConf_supi_noRev.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_cleanAttack_injectiveagreement_ue_hss_keyConf_supi_noRev.secrecy_ue_supi_keyConf_noRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».secrecy_ue_supi_keyConf_noRev.deep :=
  «5G_aka».Replay.refute_secrecy_ue_supi_keyConf_noRev
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_cleanAttack_injectiveagreement_ue_hss_keyConf_supi_noRev.secrecy_ue_supi_keyConf_noRev.fails via «5G_aka».Replay.refute_secrecy_ue_supi_keyConf_noRev

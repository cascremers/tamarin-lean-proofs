import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_cleanAttack_secrecy_ue_supi_keyConf_noRev.NC_cleanAttack_secrecy_ue_supi_keyConf_noRev_HonestKeyConfProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.executability_keyConf_honest` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_cleanAttack_secrecy_ue_supi_keyConf_noRev.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_cleanAttack_secrecy_ue_supi_keyConf_noRev.executability_keyConf_honest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».executability_keyConf_honest.deep :=
  «5G_aka».Replay.prove_executability_keyConf_honest
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_cleanAttack_secrecy_ue_supi_keyConf_noRev.executability_keyConf_honest.holds via «5G_aka».Replay.prove_executability_keyConf_honest

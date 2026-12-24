import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_noninjectiveagreement_ue_hss_kseaf_noRev.NC_noninjectiveagreement_ue_hss_kseaf_noRev_OtherNetworkTwoUeProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.cleanAttack_secrecy_ue_supi_noRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_noninjectiveagreement_ue_hss_kseaf_noRev.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_noninjectiveagreement_ue_hss_kseaf_noRev.cleanAttack_secrecy_ue_supi_noRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».cleanAttack_secrecy_ue_supi_noRev.deep :=
  «5G_aka».Replay.refute_cleanAttack_secrecy_ue_supi_noRev
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_noninjectiveagreement_ue_hss_kseaf_noRev.cleanAttack_secrecy_ue_supi_noRev.fails via «5G_aka».Replay.refute_cleanAttack_secrecy_ue_supi_noRev

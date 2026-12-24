import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_cleanAttack_injectiveagreement_seaf_ue_supi_noRev.NC_cleanAttack_injectiveagreement_seaf_ue_supi_noRev_UePrefixProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.weakagreement_ue_seaf_noRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_cleanAttack_injectiveagreement_seaf_ue_supi_noRev.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_cleanAttack_injectiveagreement_seaf_ue_supi_noRev.weakagreement_ue_seaf_noRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».weakagreement_ue_seaf_noRev.deep :=
  «5G_aka».Replay.refute_weakagreement_ue_seaf_noRev
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_cleanAttack_injectiveagreement_seaf_ue_supi_noRev.weakagreement_ue_seaf_noRev.fails via «5G_aka».Replay.refute_weakagreement_ue_seaf_noRev

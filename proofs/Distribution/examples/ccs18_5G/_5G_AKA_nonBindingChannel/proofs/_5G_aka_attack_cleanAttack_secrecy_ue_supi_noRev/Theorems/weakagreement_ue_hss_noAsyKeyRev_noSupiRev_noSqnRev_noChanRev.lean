import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.SharedResults.NCPrintedSecondWeakUeHssCexProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_cleanAttack_secrecy_ue_supi_noRev.weakagreement_ue_hss_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».weakagreement_ue_hss_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep :=
  _root_.«5G_aka».weakagreement_ue_hss_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.fails

import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.Secrecy.SharedResults.NC_cleanAttack_secrecy_hss_supi_noRev_DesyncProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.executability_desync.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».executability_desync.deep :=
  _root_.«5G_aka».executability_desync.holds

import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs.Shared.SharedResults.BC_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev_DesyncProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.executability_desync.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».executability_desync.deep :=
  _root_.«5G_aka».executability_desync.holds

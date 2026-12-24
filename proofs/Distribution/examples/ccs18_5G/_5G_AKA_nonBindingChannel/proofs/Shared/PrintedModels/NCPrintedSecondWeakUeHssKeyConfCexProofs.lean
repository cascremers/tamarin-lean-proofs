import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.Secrecy.NC_cleanAttack_secrecy_hss_supi_noRev
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.PrintedModels.NCPrintedSecondWeakUeHssCexProofs

namespace «5G_aka»

open NCPrintedSecondWeakUeHssCex

theorem weakagreement_ue_hss_keyConf_refuted :
    ¬ weakagreement_ue_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev := fun h =>
  TamarinDyLean.ev_false (actAt_iff s12) (by native_decide)
    ((weakagreement_ue_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep_iff s12).1
      (h s12 reachable linear restrictions_hold))

end «5G_aka»

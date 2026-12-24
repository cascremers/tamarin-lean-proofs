import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.ServiceCodes

namespace UP_5G_Prose_authentication_protocol.secrecy_remote_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noDiscoveryKeyRev_noAllchanRev
open Tamarin.Semantics UP_5G_Prose_authentication_protocol.ServiceCodes

theorem proof : UP_5G_Prose_authentication_protocol.secrecy_remote_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noDiscoveryKeyRev_noAllchanRev := by
  intro tr adm θ _ who _ secret _ t event
  by_cases disclosed : Compromised tr
  · iterate 6 apply Or.inr
    exact disclosed
  · apply Or.inl
    rintro ⟨u,known⟩
    exact neverKnown adm.1 disclosed event known

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.secrecy_remote_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noDiscoveryKeyRev_noAllchanRev

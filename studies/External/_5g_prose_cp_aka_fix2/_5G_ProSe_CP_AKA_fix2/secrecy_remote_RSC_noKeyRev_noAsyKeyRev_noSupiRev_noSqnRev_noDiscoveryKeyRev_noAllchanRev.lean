import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.ServiceCodes

namespace CP_5G_Prose_authentication_protocol.secrecy_remote_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noDiscoveryKeyRev_noAllchanRev
open Tamarin.Semantics CP_5G_Prose_authentication_protocol.ServiceCodes

theorem proof : CP_5G_Prose_authentication_protocol.secrecy_remote_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noDiscoveryKeyRev_noAllchanRev := by
  intro tr adm θ _ who _ secret _ t event
  by_cases disclosed : Compromised tr
  · iterate 6 apply Or.inr
    exact disclosed
  · apply Or.inl
    rintro ⟨u,known⟩
    exact neverKnown adm.1 disclosed event known

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.secrecy_remote_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noDiscoveryKeyRev_noAllchanRev

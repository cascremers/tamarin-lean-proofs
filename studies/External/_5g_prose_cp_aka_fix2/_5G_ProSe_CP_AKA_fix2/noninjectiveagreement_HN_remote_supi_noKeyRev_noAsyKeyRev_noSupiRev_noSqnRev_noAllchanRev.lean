import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.SubscriberAgreement

namespace CP_5G_Prose_authentication_protocol.noninjectiveagreement_HN_remote_supi_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics

theorem proof : CP_5G_Prose_authentication_protocol.noninjectiveagreement_HN_remote_supi_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ a _ b _ z _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  rcases SubscriberAgreement.supi valid (x := a) (y := b) (z := z) seen with run | leak
  · exact Or.inl run
  · exact Or.inr (Or.inl leak)

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.noninjectiveagreement_HN_remote_supi_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev

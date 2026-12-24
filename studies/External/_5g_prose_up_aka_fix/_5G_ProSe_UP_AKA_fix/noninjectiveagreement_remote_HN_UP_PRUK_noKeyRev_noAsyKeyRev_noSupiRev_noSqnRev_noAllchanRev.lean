import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.SubscriberAgreement

namespace UP_5G_Prose_authentication_protocol.noninjectiveagreement_remote_HN_UP_PRUK_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics

theorem proof : UP_5G_Prose_authentication_protocol.noninjectiveagreement_remote_HN_UP_PRUK_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ a _ b _ z _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  rcases SubscriberAgreement.key valid (x := a) (y := b) (z := z) seen with run | leak
  · exact Or.inl run
  · exact Or.inr (Or.inl leak)

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.noninjectiveagreement_remote_HN_UP_PRUK_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev

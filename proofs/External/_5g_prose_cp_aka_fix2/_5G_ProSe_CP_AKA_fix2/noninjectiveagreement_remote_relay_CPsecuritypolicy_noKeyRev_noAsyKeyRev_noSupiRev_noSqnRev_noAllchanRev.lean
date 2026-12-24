import External.Shared.ProSeAKA.PeerAgreement

namespace CP_5G_Prose_authentication_protocol.noninjectiveagreement_remote_relay_CPsecuritypolicy_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics CorpusLarge.Prose

theorem proof : CP_5G_Prose_authentication_protocol.noninjectiveagreement_remote_relay_CPsecuritypolicy_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ a _ b _ z _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases channel : Derivation.NoChannelLeak .cp ex
  · by_cases leak : AgreementEvents.Compromised .cp ex t
    · exact Or.inr (Or.inl leak)
    obtain ⟨u,run,_⟩ := PeerAgreement.agreement (m := .cp) valid .remote .control channel (x := a) (y := b) (z := z) seen leak
    exact Or.inl ⟨u,run⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.not_not.mp channel))))))

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.noninjectiveagreement_remote_relay_CPsecuritypolicy_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev

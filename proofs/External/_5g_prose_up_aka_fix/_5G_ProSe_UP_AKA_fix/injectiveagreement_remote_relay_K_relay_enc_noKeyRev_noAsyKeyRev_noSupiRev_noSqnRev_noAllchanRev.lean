import External.Shared.ProSeAKA.InjectivePeerAgreement

namespace UP_5G_Prose_authentication_protocol.injectiveagreement_remote_relay_K_relay_enc_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics CorpusLarge.Prose

theorem proof : UP_5G_Prose_authentication_protocol.injectiveagreement_remote_relay_K_relay_enc_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ a _ b _ z _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases channel : Derivation.NoChannelLeak .up ex
  · by_cases leak : AgreementEvents.Compromised .up ex t
    · exact Or.inr (Or.inl leak)
    obtain ⟨u,run,lt⟩ := PeerAgreement.agreement (m := .up) valid .remote .encryption channel (x := a) (y := b) (z := z) seen leak
    refine Or.inl ⟨u,run,lt,?_⟩
    rintro ⟨a',_,b',_,u',other,diff⟩
    exact diff (PeerAgreement.uniqueCommit (m := .up) valid .remote (.key .encryption) channel
      (a := a) (b := b) (a' := a') (b' := b') (k := z) seen other)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.not_not.mp channel))))))

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.injectiveagreement_remote_relay_K_relay_enc_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev

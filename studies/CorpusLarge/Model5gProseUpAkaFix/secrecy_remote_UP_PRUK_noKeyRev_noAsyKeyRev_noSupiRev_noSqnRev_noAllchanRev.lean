import CorpusLarge.Model5gProseUpAkaFix.SubscriberSecrecy

namespace UP_5G_Prose_authentication_protocol.secrecy_remote_UP_PRUK_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics CorpusLarge.Prose

theorem proof : UP_5G_Prose_authentication_protocol.secrecy_remote_UP_PRUK_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ who _ x _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases leak : AgreementEvents.Compromised .up ex t
  · exact Or.inr (Or.inl leak)
  · apply Or.inl
    rintro ⟨u,known⟩
    exact leak (SubscriberSecrecy.privateKey valid false (who := who) (x := x) seen known)

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.secrecy_remote_UP_PRUK_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev

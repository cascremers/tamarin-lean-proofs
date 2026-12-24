import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.NetworkKeySchedule

namespace UP_5G_Prose_authentication_protocol.secrecy_PKMF_K_NRp_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics CorpusLarge.Prose Derivation UP_5G_Prose_authentication_protocol.NetworkKeySchedule

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : UP_5G_Prose_authentication_protocol.secrecy_PKMF_K_NRp_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ who _ x _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases channel : NoChannelLeak m ex
  · by_cases leak : AgreementEvents.Compromised m ex t
    · exact Or.inr (Or.inl leak)
    apply Or.inl
    rintro ⟨u,known⟩
    obtain ⟨ep,he,i,σ,fire,rfl,same⟩ := captureSecret (m := m) valid "PKMF" "K_NRp" (who := who) (x := x) seen
    change ep ∈ [(R[22],R[22].actions[4])] at he
    obtain rfl := List.mem_singleton.mp he
    have held := servingKeys valid channel fire
    have key := transportKey (m := m) (b := v σ "idHN") (l := x) held rfl (Option.some.inj same)
    exact Held.private (m := m) (ex := ex) (x := x) valid key channel ((fire.firingAt valid).action R[22].actions[15] (List.getElem_mem ..)) leak known
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.not_not.mp channel))))))

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.secrecy_PKMF_K_NRp_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev

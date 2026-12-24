import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.IdentifierOrigins

namespace UP_5G_Prose_authentication_protocol.secrecy_relay_UP_PRUK_ID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics CorpusLarge.Prose Derivation UP_5G_Prose_authentication_protocol.IdentifierOrigins
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : UP_5G_Prose_authentication_protocol.secrecy_relay_UP_PRUK_ID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ who _ x _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases channel : NoChannelLeak m ex
  · by_cases leak : AgreementEvents.Compromised m ex t
    · exact Or.inr (Or.inl leak)
    apply Or.inl
    rintro ⟨u,known⟩
    obtain ⟨ep,he,i,σ,fire,rfl,same⟩ := captureSecret (m := m) valid "relay" "UPPRUKID" (who := who) (x := x) seen
    change ep ∈ [(R[25],R[25].actions[13])] at he
    obtain rfl := List.mem_singleton.mp he
    have quiet : QuietHome m ex (m.cls (v σ "idHN")) := quietHome (m := m) valid ((fire.firingAt valid).action R[25].actions[28] (List.getElem_mem ..)) leak
    have bound : Issued ex (m.cls (v σ "idHN")) (m.cls (v σ "UP_PRUKID")) := relay valid channel fire
    have id : m.cls (v σ "UP_PRUKID") = m.cls x := Option.some.inj same
    rw [id] at bound
    exact privateAt valid channel quiet bound known
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.not_not.mp channel))))))

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.secrecy_relay_UP_PRUK_ID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev

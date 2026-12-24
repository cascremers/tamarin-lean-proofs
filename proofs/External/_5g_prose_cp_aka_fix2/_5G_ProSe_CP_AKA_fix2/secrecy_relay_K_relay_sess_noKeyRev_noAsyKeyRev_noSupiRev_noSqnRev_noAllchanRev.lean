import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.NetworkKeySchedule

namespace CP_5G_Prose_authentication_protocol.secrecy_relay_K_relay_sess_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics CorpusLarge.Prose Derivation CP_5G_Prose_authentication_protocol.NetworkKeySchedule

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : CP_5G_Prose_authentication_protocol.secrecy_relay_K_relay_sess_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ who _ x _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases channel : NoChannelLeak m ex
  · by_cases leak : AgreementEvents.Compromised m ex t
    · exact Or.inr (Or.inl leak)
    apply Or.inl
    rintro ⟨u,known⟩
    obtain ⟨ep,he,i,σ,fire,rfl,same⟩ := captureSecret (m := m) valid "relay" "K_relay_sess" (who := who) (x := x) seen
    change ep ∈ [(R[35],R[35].actions[16])] at he
    obtain rfl := List.mem_singleton.mp he
    have held := (relayEnd valid channel fire).2.2.1
    have key := transportKey (m := m) (b := v σ "idHN") (l := x) held rfl (Option.some.inj same)
    exact Held.private (m := m) (ex := ex) (x := x) valid key channel ((fire.firingAt valid).action R[35].actions[25] (List.getElem_mem ..)) leak known
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.not_not.mp channel))))))

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.secrecy_relay_K_relay_sess_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev

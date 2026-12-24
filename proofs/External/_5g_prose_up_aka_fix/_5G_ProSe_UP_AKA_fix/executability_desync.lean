import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RecoveryRun

namespace UP_5G_Prose_authentication_protocol.executability_desync
open Tamarin.Semantics GroundExecution RecoveryRun RecoveryRun.First
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

private abbrev sourceTheory := UP_5G_Prose_authentication_protocol.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations

theorem proof : UP_5G_Prose_authentication_protocol.executability_desync := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m128.term, m128.built, 98,
    ⟨(hasAction_sound (i := 97) (rep := rep) («as» := witness) (name := "HN_Resync_End") (args := [m128.term]) (by decide +kernel)), ⟨(by rintro ⟨_, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by
      change (∀ (msg_HN1 : Message), InDomain sourceTheory.sig .msg msg_HN1 → (∀ (msg_HN2 : Message), InDomain sourceTheory.sig .msg msg_HN2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "HomeNet" [cls msg_HN1] time_j) ∧ (observed "HomeNet" [cls msg_HN2] time_k)) → (time_j = time_k))))))
      intro msg_HN1 _ msg_HN2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_HomeNet h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_HomeNet h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_S1 : Message), InDomain sourceTheory.sig .msg msg_S1 → (∀ (msg_S2 : Message), InDomain sourceTheory.sig .msg msg_S2 → (∀ (msg_HN1 : Message), InDomain sourceTheory.sig .msg msg_HN1 → (∀ (msg_HN2 : Message), InDomain sourceTheory.sig .msg msg_HN2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Subscribe" [cls msg_S1, cls msg_HN1] time_j) ∧ (observed "Subscribe" [cls msg_S2, cls msg_HN2] time_k)) → (time_j = time_k))))))))
      intro msg_S1 _ msg_S2 _ msg_HN1 _ msg_HN2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Subscribe h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Subscribe h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_PKMF1 : Message), InDomain sourceTheory.sig .msg msg_PKMF1 → (∀ (msg_PKMF2 : Message), InDomain sourceTheory.sig .msg msg_PKMF2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "PKMF_relay" [cls msg_PKMF1] time_j) ∧ (observed "PKMF_relay" [cls msg_PKMF2] time_k)) → (time_j = time_k))))))
      intro msg_PKMF1 _ msg_PKMF2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_PKMF_relay h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_PKMF_relay h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_relay1 : Message), InDomain sourceTheory.sig .msg msg_relay1 → (∀ (msg_relay2 : Message), InDomain sourceTheory.sig .msg msg_relay2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "CreateRelay" [cls msg_relay1] time_j) ∧ (observed "CreateRelay" [cls msg_relay2] time_k)) → (time_j = time_k))))))
      intro msg_relay1 _ msg_relay2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_CreateRelay h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_CreateRelay h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_PKMFID1 : Message), InDomain sourceTheory.sig .msg msg_PKMFID1 → (∀ (msg_PKMFID2 : Message), InDomain sourceTheory.sig .msg msg_PKMFID2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Start_PKMF_Session" [cls msg_PKMFID1] time_j) ∧ (observed "Start_PKMF_Session" [cls msg_PKMFID2] time_k)) → (time_j = time_k))))))
      intro msg_PKMFID1 _ msg_PKMFID2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Start_PKMF_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_PKMF_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_supi_relay1 : Message), InDomain sourceTheory.sig .msg msg_supi_relay1 → (∀ (msg_supi_relay2 : Message), InDomain sourceTheory.sig .msg msg_supi_relay2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Start_relay_Session" [cls msg_supi_relay1] time_j) ∧ (observed "Start_relay_Session" [cls msg_supi_relay2] time_k)) → (time_j = time_k))))))
      intro msg_supi_relay1 _ msg_supi_relay2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Start_relay_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_relay_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_UE1 : Message), InDomain sourceTheory.sig .msg msg_UE1 → (∀ (msg_UE2 : Message), InDomain sourceTheory.sig .msg msg_UE2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Start_UE_Session" [cls msg_UE1] time_j) ∧ (observed "Start_UE_Session" [cls msg_UE2] time_k)) → (time_j = time_k))))))
      intro msg_UE1 _ msg_UE2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Start_UE_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_UE_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Sqn_UE_Desync" [] time_j) ∧ (observed "Sqn_UE_Desync" [] time_k)) → (time_j = time_k))))
      intro time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Sqn_UE_Desync h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Sqn_UE_Desync h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), (by
      change (∀ (msg_HN1 : Message), InDomain sourceTheory.sig .msg msg_HN1 → (∀ (msg_HN2 : Message), InDomain sourceTheory.sig .msg msg_HN2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Start_HN_Session" [cls msg_HN1] time_j) ∧ (observed "Start_HN_Session" [cls msg_HN2] time_k)) → (time_j = time_k))))))
      intro msg_HN1 _ msg_HN2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Start_HN_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_HN_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end UP_5G_Prose_authentication_protocol.executability_desync

import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RecoveryRun

namespace CP_5G_Prose_authentication_protocol.executability_resync_HN
open Tamarin.Semantics GroundExecution RecoveryRun RecoveryRun.Both
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

private abbrev sourceTheory := CP_5G_Prose_authentication_protocol.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations

theorem proof : CP_5G_Prose_authentication_protocol.executability_resync_HN := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨42, 64, 84, 125, m14.term, m14.built,
    ⟨⟨42, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(hasAction_sound (i := 63) (rep := rep) («as» := witness) (name := "HN_Resync_End") (args := [(.app "union" [(.app "union" [(.app "union" [(.pub "1".toUTF8 : Message),(.pub "1".toUTF8 : Message)]),(.pub "1".toUTF8 : Message)]),(.pub "1".toUTF8 : Message)])]) (by decide +kernel)), ⟨⟨84, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨125, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨(by decide : (42 : Rat) < 64), ⟨(by decide : (64 : Rat) < 84), ⟨(by decide : (84 : Rat) < 125), ⟨(by rintro ⟨_, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by
      change (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Sqn_UE_Desync" [] time_j) ∧ (observed "Sqn_UE_Desync" [] time_k)) → (time_j = time_k))))
      intro time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Sqn_UE_Desync h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Sqn_UE_Desync h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "HN_Resync_End" [cls msg_a] time_j) ∧ (observed "HN_Resync_End" [cls msg_b] time_k)) → (time_j = time_k))))))
      intro msg_a _ msg_b _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_HN_Resync_End h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_HN_Resync_End h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "Remote_EndConf" [] time_j) ∧ (observed "Remote_EndConf" [] time_k)) → (time_j = time_k))))
      intro time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Remote_EndConf h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Remote_EndConf h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_HN1 : Message), InDomain sourceTheory.sig .msg msg_HN1 → (∀ (msg_HN2 : Message), InDomain sourceTheory.sig .msg msg_HN2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "HomeNet" [cls msg_HN1] time_j) ∧ (observed "HomeNet" [cls msg_HN2] time_k)) → (time_j = time_k))))))
      intro msg_HN1 _ msg_HN2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_HomeNet h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_HomeNet h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_SN1 : Message), InDomain sourceTheory.sig .msg msg_SN1 → (∀ (msg_SN2 : Message), InDomain sourceTheory.sig .msg msg_SN2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "ServNet" [cls msg_SN1] time_j) ∧ (observed "ServNet" [cls msg_SN2] time_k)) → (time_j = time_k))))))
      intro msg_SN1 _ msg_SN2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_ServNet h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_ServNet h1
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
      change (∀ (msg_relay1 : Message), InDomain sourceTheory.sig .msg msg_relay1 → (∀ (msg_relay2 : Message), InDomain sourceTheory.sig .msg msg_relay2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "CreateRelay" [cls msg_relay1] time_j) ∧ (observed "CreateRelay" [cls msg_relay2] time_k)) → (time_j = time_k))))))
      intro msg_relay1 _ msg_relay2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_CreateRelay h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_CreateRelay h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_S1 : Message), InDomain sourceTheory.sig .msg msg_S1 → (∀ (msg_S2 : Message), InDomain sourceTheory.sig .msg msg_S2 → (∀ (msg_H1 : Message), InDomain sourceTheory.sig .msg msg_H1 → (∀ (msg_H2 : Message), InDomain sourceTheory.sig .msg msg_H2 → (∀ (msg_sqn_root1 : Message), InDomain sourceTheory.sig .msg msg_sqn_root1 → (∀ (msg_sqn_root2 : Message), InDomain sourceTheory.sig .msg msg_sqn_root2 → (∀ (time_k : Rat), (∀ (time_j : Rat), (((observed "Sqn_Create" [cls msg_S1, cls msg_H1, cls msg_sqn_root1] time_j) ∧ (observed "Sqn_Create" [cls msg_S2, cls msg_H2, cls msg_sqn_root2] time_k)) → (time_j = time_k))))))))))
      intro msg_S1 _ msg_S2 _ msg_H1 _ msg_H2 _ msg_sqn_root1 _ msg_sqn_root2 _ time_k time_j
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Sqn_Create h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Sqn_Create h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_UE1 : Message), InDomain sourceTheory.sig .msg msg_UE1 → (∀ (msg_UE2 : Message), InDomain sourceTheory.sig .msg msg_UE2 → (∀ (msg_UE3 : Message), InDomain sourceTheory.sig .msg msg_UE3 → (∀ (time_j : Rat), (∀ (time_k : Rat), (∀ (time_l : Rat), (((observed "Start_UE_Session" [cls msg_UE1] time_j) ∧ ((observed "Start_UE_Session" [cls msg_UE2] time_k) ∧ ((observed "Start_UE_Session" [cls msg_UE3] time_l) ∧ (¬ (time_j = time_k))))) → ((time_j = time_l) ∨ (time_k = time_l)))))))))
      intro msg_UE1 _ msg_UE2 _ msg_UE3 _ time_j time_k time_l
      rintro ⟨h0, ⟨h1, ⟨h2, h3⟩⟩⟩
      have rows_h0 := possibilities_Start_UE_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_UE_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      have rows_h2 := possibilities_Start_UE_Session h2
      simp only [List.cons.injEq, and_true] at rows_h2
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_HN1 : Message), InDomain sourceTheory.sig .msg msg_HN1 → (∀ (msg_HN2 : Message), InDomain sourceTheory.sig .msg msg_HN2 → (∀ (msg_HN3 : Message), InDomain sourceTheory.sig .msg msg_HN3 → (∀ (time_j : Rat), (∀ (time_k : Rat), (∀ (time_l : Rat), (((observed "Start_HN_Session" [cls msg_HN1] time_j) ∧ ((observed "Start_HN_Session" [cls msg_HN2] time_k) ∧ ((observed "Start_HN_Session" [cls msg_HN3] time_l) ∧ (¬ (time_j = time_k))))) → ((time_j = time_l) ∨ (time_k = time_l)))))))))
      intro msg_HN1 _ msg_HN2 _ msg_HN3 _ time_j time_k time_l
      rintro ⟨h0, ⟨h1, ⟨h2, h3⟩⟩⟩
      have rows_h0 := possibilities_Start_HN_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_HN_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      have rows_h2 := possibilities_Start_HN_Session h2
      simp only [List.cons.injEq, and_true] at rows_h2
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_supi_relay1 : Message), InDomain sourceTheory.sig .msg msg_supi_relay1 → (∀ (msg_supi_relay2 : Message), InDomain sourceTheory.sig .msg msg_supi_relay2 → (∀ (msg_supi_relay3 : Message), InDomain sourceTheory.sig .msg msg_supi_relay3 → (∀ (time_j : Rat), (∀ (time_k : Rat), (∀ (time_l : Rat), (((observed "Start_relay_Session" [cls msg_supi_relay1] time_j) ∧ ((observed "Start_relay_Session" [cls msg_supi_relay2] time_k) ∧ ((observed "Start_relay_Session" [cls msg_supi_relay3] time_l) ∧ (¬ (time_j = time_k))))) → ((time_j = time_l) ∨ (time_k = time_l)))))))))
      intro msg_supi_relay1 _ msg_supi_relay2 _ msg_supi_relay3 _ time_j time_k time_l
      rintro ⟨h0, ⟨h1, ⟨h2, h3⟩⟩⟩
      have rows_h0 := possibilities_Start_relay_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_relay_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      have rows_h2 := possibilities_Start_relay_Session h2
      simp only [List.cons.injEq, and_true] at rows_h2
      try simp only [← Msg.cls_eq_iff] at *
      grind), (by
      change (∀ (msg_SNID1 : Message), InDomain sourceTheory.sig .msg msg_SNID1 → (∀ (msg_SNID2 : Message), InDomain sourceTheory.sig .msg msg_SNID2 → (∀ (msg_SNID3 : Message), InDomain sourceTheory.sig .msg msg_SNID3 → (∀ (time_j : Rat), (∀ (time_k : Rat), (∀ (time_l : Rat), (((observed "Start_AMF_Session" [cls msg_SNID1] time_j) ∧ ((observed "Start_AMF_Session" [cls msg_SNID2] time_k) ∧ ((observed "Start_AMF_Session" [cls msg_SNID3] time_l) ∧ (¬ (time_j = time_k))))) → ((time_j = time_l) ∨ (time_k = time_l)))))))))
      intro msg_SNID1 _ msg_SNID2 _ msg_SNID3 _ time_j time_k time_l
      rintro ⟨h0, ⟨h1, ⟨h2, h3⟩⟩⟩
      have rows_h0 := possibilities_Start_AMF_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_AMF_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      have rows_h2 := possibilities_Start_AMF_Session h2
      simp only [List.cons.injEq, and_true] at rows_h2
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end CP_5G_Prose_authentication_protocol.executability_resync_HN

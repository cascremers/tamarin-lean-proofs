import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RecoveryRun

namespace UP_5G_Prose_authentication_protocol.executability_resync
open Tamarin.Semantics GroundExecution RecoveryRun RecoveryRun.Both
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

private abbrev sourceTheory := UP_5G_Prose_authentication_protocol.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations

theorem proof : UP_5G_Prose_authentication_protocol.executability_resync := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨45, 98, 121, 139, m11.term, m11.built,
    ⟨⟨45, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(hasAction_sound (i := 97) (rep := rep) («as» := witness) (name := "HN_Resync_End") (args := [(.app "union" [(.app "union" [(.app "union" [(.pub "1".toUTF8 : Message),(.pub "1".toUTF8 : Message)]),(.pub "1".toUTF8 : Message)]),(.pub "1".toUTF8 : Message)])]) (by decide +kernel)), ⟨⟨121, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨139, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))⟩, ⟨(by decide : (45 : Rat) < 98), ⟨(by decide : (98 : Rat) < 121), ⟨(by decide : (121 : Rat) < 139), ⟨(by rintro ⟨_, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by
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
      change (∀ (msg_PKMF1 : Message), InDomain sourceTheory.sig .msg msg_PKMF1 → (∀ (msg_PKMF2 : Message), InDomain sourceTheory.sig .msg msg_PKMF2 → (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "PKMF_relay" [cls msg_PKMF1] time_j) ∧ (observed "PKMF_relay" [cls msg_PKMF2] time_k)) → (time_j = time_k))))))
      intro msg_PKMF1 _ msg_PKMF2 _ time_j time_k
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_PKMF_relay h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_PKMF_relay h1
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
      change (∀ (msg_PKMFID1 : Message), InDomain sourceTheory.sig .msg msg_PKMFID1 → (∀ (msg_PKMFID2 : Message), InDomain sourceTheory.sig .msg msg_PKMFID2 → (∀ (msg_PKMFID3 : Message), InDomain sourceTheory.sig .msg msg_PKMFID3 → (∀ (time_j : Rat), (∀ (time_k : Rat), (∀ (time_l : Rat), (((observed "Start_PKMF_Session" [cls msg_PKMFID1] time_j) ∧ ((observed "Start_PKMF_Session" [cls msg_PKMFID2] time_k) ∧ ((observed "Start_PKMF_Session" [cls msg_PKMFID3] time_l) ∧ (¬ (time_j = time_k))))) → ((time_j = time_l) ∨ (time_k = time_l)))))))))
      intro msg_PKMFID1 _ msg_PKMFID2 _ msg_PKMFID3 _ time_j time_k time_l
      rintro ⟨h0, ⟨h1, ⟨h2, h3⟩⟩⟩
      have rows_h0 := possibilities_Start_PKMF_Session h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Start_PKMF_Session h1
      simp only [List.cons.injEq, and_true] at rows_h1
      have rows_h2 := possibilities_Start_PKMF_Session h2
      simp only [List.cons.injEq, and_true] at rows_h2
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end UP_5G_Prose_authentication_protocol.executability_resync

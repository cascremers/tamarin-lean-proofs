import TamarinDyLean.ProtocolProofs.GroundSingle
import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Proposal.SANITY_DynamicStateLossBPossible
open Tamarin.Semantics GroundExecution
open Proposal

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := Proposal.deep

private def m0 : Value sourceTheory.sig := .fresh 4
private def m1 : Value sourceTheory.sig := .fresh 5
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .fresh 7
private def m4 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value sourceTheory.sig := .fresh 8
private def m6 : Value sourceTheory.sig := .fresh 6
private def m7 : Value sourceTheory.sig := .fresh 0
private def m8 : Value sourceTheory.sig := .fresh 1
private def m9 : Value sourceTheory.sig := .fresh 2
private def m10 : Value sourceTheory.sig := .fresh 3
private def m11 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- CreateUser
    GroundBindings.protocolStep sourceTheory 0 (by decide) { fresh := [("id", 0)], messages := [] },
    fresh sourceTheory 1,
    -- CreateUserDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) { fresh := [("uid", 0), ("did", 1)], messages := [] },
    fresh sourceTheory 2,
    -- CreateUser
    GroundBindings.protocolStep sourceTheory 0 (by decide) { fresh := [("id", 2)], messages := [] },
    fresh sourceTheory 3,
    -- CreateUserDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) { fresh := [("uid", 2), ("did", 3)], messages := [] },
    fresh sourceTheory 4,
    fresh sourceTheory 5,
    fresh sourceTheory 6,
    -- CreateDynamicState
    GroundBindings.protocolStep sourceTheory 2 (by decide) { fresh := [("uidA", 0), ("uidB", 2), ("idA", 1), ("idB", 3), ("rk", 4), ("next_rk", 5), ("sid", 6)], messages := [] },
    fresh sourceTheory 7,
    -- UpdateDynamicStateB_Sender
    GroundBindings.protocolStep sourceTheory 5 (by decide) { fresh := [("sid", 6), ("uidA", 0), ("idA", 1), ("uidB", 2), ("idB", 3), ("new_rootkey", 7)], messages := [("old_keys", m0), ("latest", m1)] },
    -- UpdateDynamicStateA_Receiver
    GroundBindings.protocolStep sourceTheory 6 (by decide) { fresh := [("sid", 6), ("uidA", 0), ("idA", 1), ("uidB", 2), ("idB", 3), ("new_rootkey", 7)], messages := [("old_keys", m0), ("latest", m1)] },
    fresh sourceTheory 8,
    -- UpdateDynamicStateA_Sender
    GroundBindings.protocolStep sourceTheory 3 (by decide) { fresh := [("sid", 6), ("uidA", 0), ("idA", 1), ("uidB", 2), ("idB", 3), ("new_rootkey", 8)], messages := [("old_keys", m2), ("latest", m3)] },
    -- UpdateDynamicStateB_Receiver
    GroundBindings.protocolStep sourceTheory 4 (by decide) { fresh := [("sid", 6), ("uidA", 0), ("idA", 1), ("uidB", 2), ("idB", 3), ("new_rootkey", 8)], messages := [("old_keys", m2), ("latest", m3)] },
    -- DynamicStateLossB
    GroundBindings.protocolStep sourceTheory 17 (by decide) { fresh := [("sid", 6), ("uidA", 0), ("idA", 1), ("uidB", 2), ("idB", 3)], messages := [("old_keys", m4), ("latest", m5)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CreateDynamicState {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreateDynamicState" xs q) :
    (q = 12 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m2.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(12, [m6.term, m7.term, m8.term, m9.term, m10.term, m2.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_CreatedUserDevice {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreatedUserDevice" xs q) :
    (q = 4 ∧ xs = [cls m7.term, cls m8.term]) ∨
    (q = 8 ∧ xs = [cls m9.term, cls m10.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(4, [m7.term, m8.term]), (8, [m9.term, m10.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_DynamicStateLossB {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "DynamicStateLossB" xs q) :
    (q = 19 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(19, [m6.term, m7.term, m8.term, m9.term, m10.term, m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_HonestReceiveStep {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HonestReceiveStep" xs q) :
    (q = 15 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m4.term]) ∨
    (q = 18 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(15, [m6.term, m7.term, m8.term, m9.term, m10.term, m4.term]), (18, [m6.term, m7.term, m8.term, m9.term, m10.term, m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_HonestSendStep {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HonestSendStep" xs q) :
    (q = 14 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m4.term]) ∨
    (q = 17 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m6.term, m7.term, m8.term, m9.term, m10.term, m4.term]), (17, [m6.term, m7.term, m8.term, m9.term, m10.term, m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_HonestStep {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HonestStep" xs q) :
    (q = 14 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m4.term]) ∨
    (q = 15 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m4.term]) ∨
    (q = 17 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m11.term]) ∨
    (q = 18 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m6.term, m7.term, m8.term, m9.term, m10.term, m4.term]), (15, [m6.term, m7.term, m8.term, m9.term, m10.term, m4.term]), (17, [m6.term, m7.term, m8.term, m9.term, m10.term, m11.term]), (18, [m6.term, m7.term, m8.term, m9.term, m10.term, m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_UpdateDynamicStateA_Receiver {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UpdateDynamicStateA_Receiver" xs q) :
    (q = 15 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m2.term, cls m4.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(15, [m6.term, m7.term, m8.term, m9.term, m10.term, m2.term, m4.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UpdateDynamicStateA_Sender {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UpdateDynamicStateA_Sender" xs q) :
    (q = 17 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m4.term, cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m6.term, m7.term, m8.term, m9.term, m10.term, m4.term, m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UpdateDynamicStateB_Receiver {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UpdateDynamicStateB_Receiver" xs q) :
    (q = 18 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m4.term, cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m6.term, m7.term, m8.term, m9.term, m10.term, m4.term, m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UpdateDynamicStateB_Sender {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UpdateDynamicStateB_Sender" xs q) :
    (q = 14 ∧ xs = [cls m6.term, cls m7.term, cls m8.term, cls m9.term, cls m10.term, cls m2.term, cls m4.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m6.term, m7.term, m8.term, m9.term, m10.term, m2.term, m4.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_SingleDevicePerUser : Models sourceTheory.sig (actionsTrace witness) Proposal.SingleDevicePerUser.deep := by
  intro θ _
  change (∀ (msg_uid : Message), InDomain sourceTheory.sig .msg msg_uid → (∀ (msg_did1 : Message), InDomain sourceTheory.sig .msg msg_did1 → (∀ (msg_did2 : Message), InDomain sourceTheory.sig .msg msg_did2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "CreatedUserDevice" [cls msg_uid, cls msg_did1] time_i) ∧ (observed "CreatedUserDevice" [cls msg_uid, cls msg_did2] time_j)) → (time_i = time_j)))))))
  intro msg_uid _ msg_did1 _ msg_did2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_CreatedUserDevice h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_CreatedUserDevice h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m7.term ≠ cls m9.term :=
    distinctMessages m7.term m9.term (by decide +kernel)
  have apart1 : cls m8.term ≠ cls m10.term :=
    distinctMessages m8.term m10.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_NoConsecutiveSendingPhasesA : Models sourceTheory.sig (actionsTrace witness) Proposal.NoConsecutiveSendingPhasesA.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_old_rk : Message), InDomain sourceTheory.sig .msg msg_old_rk → (∀ (msg_new_rk : Message), InDomain sourceTheory.sig .msg msg_new_rk → (∀ (msg_next_rk : Message), InDomain sourceTheory.sig .msg msg_next_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateDynamicStateA_Sender" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_old_rk, cls msg_new_rk] time_i) ∧ (observed "UpdateDynamicStateA_Sender" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_new_rk, cls msg_next_rk] time_j)) → False)))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_old_rk _ msg_new_rk _ msg_next_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UpdateDynamicStateA_Sender h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UpdateDynamicStateA_Sender h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m11.term ≠ cls m4.term :=
    distinctMessages m11.term m4.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_NoConsecutiveReceivingPhasesB : Models sourceTheory.sig (actionsTrace witness) Proposal.NoConsecutiveReceivingPhasesB.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_old_rk : Message), InDomain sourceTheory.sig .msg msg_old_rk → (∀ (msg_new_rk : Message), InDomain sourceTheory.sig .msg msg_new_rk → (∀ (msg_next_rk : Message), InDomain sourceTheory.sig .msg msg_next_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateDynamicStateB_Receiver" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_old_rk, cls msg_new_rk] time_i) ∧ (observed "UpdateDynamicStateB_Receiver" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_new_rk, cls msg_next_rk] time_j)) → False)))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_old_rk _ msg_new_rk _ msg_next_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UpdateDynamicStateB_Receiver h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UpdateDynamicStateB_Receiver h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m11.term ≠ cls m4.term :=
    distinctMessages m11.term m4.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_NoConsecutiveSendingPhasesB : Models sourceTheory.sig (actionsTrace witness) Proposal.NoConsecutiveSendingPhasesB.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_old_rk : Message), InDomain sourceTheory.sig .msg msg_old_rk → (∀ (msg_new_rk : Message), InDomain sourceTheory.sig .msg msg_new_rk → (∀ (msg_next_rk : Message), InDomain sourceTheory.sig .msg msg_next_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateDynamicStateB_Sender" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_old_rk, cls msg_new_rk] time_i) ∧ (observed "UpdateDynamicStateB_Sender" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_new_rk, cls msg_next_rk] time_j)) → False)))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_old_rk _ msg_new_rk _ msg_next_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UpdateDynamicStateB_Sender h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UpdateDynamicStateB_Sender h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m4.term ≠ cls m2.term :=
    distinctMessages m4.term m2.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_NoConsecutiveReceivingPhasesA : Models sourceTheory.sig (actionsTrace witness) Proposal.NoConsecutiveReceivingPhasesA.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_old_rk : Message), InDomain sourceTheory.sig .msg msg_old_rk → (∀ (msg_new_rk : Message), InDomain sourceTheory.sig .msg msg_new_rk → (∀ (msg_next_rk : Message), InDomain sourceTheory.sig .msg msg_next_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateDynamicStateA_Receiver" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_old_rk, cls msg_new_rk] time_i) ∧ (observed "UpdateDynamicStateA_Receiver" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_new_rk, cls msg_next_rk] time_j)) → False)))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_old_rk _ msg_new_rk _ msg_next_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UpdateDynamicStateA_Receiver h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UpdateDynamicStateA_Receiver h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m4.term ≠ cls m2.term :=
    distinctMessages m4.term m2.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_SingleCompromiseForSameKeyMaterial : Models sourceTheory.sig (actionsTrace witness) Proposal.SingleCompromiseForSameKeyMaterial.deep := by
  intro θ _
  change (∀ (msg_cid1 : Message), InDomain sourceTheory.sig .msg msg_cid1 → (∀ (msg_cid2 : Message), InDomain sourceTheory.sig .msg msg_cid2 → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_rk : Message), InDomain sourceTheory.sig .msg msg_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "CompromiseDynamicStateAOrB" [cls msg_cid1, cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk] time_i) ∧ (observed "CompromiseDynamicStateAOrB" [cls msg_cid2, cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk] time_j)) → (time_i = time_j))))))))))))
  intro msg_cid1 _ msg_cid2 _ msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_StaticStateLossTerminatesDynamicStateA : Models sourceTheory.sig (actionsTrace witness) Proposal.StaticStateLossTerminatesDynamicStateA.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_rks : Message), InDomain sourceTheory.sig .msg msg_rks → (∀ (time_i : Rat), (∀ (time_j : Rat), ((((observed "StaticStateLoss" [cls msg_uidA, cls msg_idA] time_i) ∧ (observed "HonestStep" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rks] time_j)) ∧ (time_i < time_j)) → (∃ (time_h : Rat), (((observed "StaticStateRecovery" [cls msg_uidA, cls msg_idA] time_h) ∧ (time_i < time_h)) ∧ (time_h < time_j))))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_rks _ time_i time_j
  rintro ⟨⟨h0, h1⟩, h2⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_StaticStateLossTerminatesDynamicStateB : Models sourceTheory.sig (actionsTrace witness) Proposal.StaticStateLossTerminatesDynamicStateB.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_rks : Message), InDomain sourceTheory.sig .msg msg_rks → (∀ (time_i : Rat), (∀ (time_j : Rat), ((((observed "StaticStateLoss" [cls msg_uidB, cls msg_idB] time_i) ∧ (observed "HonestStep" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rks] time_j)) ∧ (time_i < time_j)) → (∃ (time_h : Rat), (((observed "StaticStateRecovery" [cls msg_uidB, cls msg_idB] time_h) ∧ (time_i < time_h)) ∧ (time_h < time_j))))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_rks _ time_i time_j
  rintro ⟨⟨h0, h1⟩, h2⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_SequentialSessions_Sending : Models sourceTheory.sig (actionsTrace witness) Proposal.SequentialSessions_Sending.deep := by
  intro θ _
  change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_rk1 : Message), InDomain sourceTheory.sig .msg msg_rk1 → (∀ (msg_rk2 : Message), InDomain sourceTheory.sig .msg msg_rk2 → (∀ (msg_rk3 : Message), InDomain sourceTheory.sig .msg msg_rk3 → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), ((((((observed "CreateDynamicState" [cls msg_sid1, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk1] time_i) ∧ (observed "CreateDynamicState" [cls msg_sid2, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk2] time_j)) ∧ (time_i < time_j)) ∧ (observed "HonestSendStep" [cls msg_sid1, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk3] time_k)) ∧ (time_j < time_k)) → False)))))))))))))
  intro msg_sid1 _ msg_sid2 _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_rk1 _ msg_rk2 _ msg_rk3 _ time_i time_j time_k
  rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have rows_h0 := possibilities_CreateDynamicState h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_CreateDynamicState h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have rows_h3 := possibilities_HonestSendStep h3
  simp only [List.cons.injEq, and_true] at rows_h3
  have apart0 : cls m11.term ≠ cls m4.term :=
    distinctMessages m11.term m4.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_SequentialSessions_Receiving : Models sourceTheory.sig (actionsTrace witness) Proposal.SequentialSessions_Receiving.deep := by
  intro θ _
  change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_rk1 : Message), InDomain sourceTheory.sig .msg msg_rk1 → (∀ (msg_rk2 : Message), InDomain sourceTheory.sig .msg msg_rk2 → (∀ (msg_rk3 : Message), InDomain sourceTheory.sig .msg msg_rk3 → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), ((((((observed "CreateDynamicState" [cls msg_sid1, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk1] time_i) ∧ (observed "CreateDynamicState" [cls msg_sid2, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk2] time_j)) ∧ (time_i < time_j)) ∧ (observed "HonestReceiveStep" [cls msg_sid1, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk3] time_k)) ∧ (time_j < time_k)) → False)))))))))))))
  intro msg_sid1 _ msg_sid2 _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_rk1 _ msg_rk2 _ msg_rk3 _ time_i time_j time_k
  rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have rows_h0 := possibilities_CreateDynamicState h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_CreateDynamicState h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have rows_h3 := possibilities_HonestReceiveStep h3
  simp only [List.cons.injEq, and_true] at rows_h3
  have apart0 : cls m11.term ≠ cls m4.term :=
    distinctMessages m11.term m4.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_NoConsecutiveReceivingPhasesB1 : Models sourceTheory.sig (actionsTrace witness) Proposal.NoConsecutiveReceivingPhasesB1.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_old_rk : Message), InDomain sourceTheory.sig .msg msg_old_rk → (∀ (msg_new_rk : Message), InDomain sourceTheory.sig .msg msg_new_rk → (∀ (msg_next_rk : Message), InDomain sourceTheory.sig .msg msg_next_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateDynamicStateB_Receiver" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_old_rk, cls msg_new_rk] time_i) ∧ (observed "UpdateDynamicStateB_Receiver_OOO" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_new_rk, cls msg_next_rk] time_j)) → False)))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_old_rk _ msg_new_rk _ msg_next_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h1).elim

private theorem law_NoConsecutiveReceivingPhasesB2 : Models sourceTheory.sig (actionsTrace witness) Proposal.NoConsecutiveReceivingPhasesB2.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_old_rk : Message), InDomain sourceTheory.sig .msg msg_old_rk → (∀ (msg_new_rk : Message), InDomain sourceTheory.sig .msg msg_new_rk → (∀ (msg_next_rk : Message), InDomain sourceTheory.sig .msg msg_next_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateDynamicStateB_Receiver_OOO" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_old_rk, cls msg_new_rk] time_i) ∧ (observed "UpdateDynamicStateB_Receiver" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_new_rk, cls msg_next_rk] time_j)) → False)))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_old_rk _ msg_new_rk _ msg_next_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_NoConsecutiveReceivingPhasesB3 : Models sourceTheory.sig (actionsTrace witness) Proposal.NoConsecutiveReceivingPhasesB3.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_old_rk : Message), InDomain sourceTheory.sig .msg msg_old_rk → (∀ (msg_new_rk : Message), InDomain sourceTheory.sig .msg msg_new_rk → (∀ (msg_next_rk : Message), InDomain sourceTheory.sig .msg msg_next_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateDynamicStateB_Receiver_OOO" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_old_rk, cls msg_new_rk] time_i) ∧ (observed "UpdateDynamicStateB_Receiver_OOO" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_new_rk, cls msg_next_rk] time_j)) → False)))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_old_rk _ msg_new_rk _ msg_next_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_NoConsecutiveReceivingPhasesA1 : Models sourceTheory.sig (actionsTrace witness) Proposal.NoConsecutiveReceivingPhasesA1.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_old_rk : Message), InDomain sourceTheory.sig .msg msg_old_rk → (∀ (msg_new_rk : Message), InDomain sourceTheory.sig .msg msg_new_rk → (∀ (msg_next_rk : Message), InDomain sourceTheory.sig .msg msg_next_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateDynamicStateA_Receiver" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_old_rk, cls msg_new_rk] time_i) ∧ (observed "UpdateDynamicStateA_Receiver_OOO" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_new_rk, cls msg_next_rk] time_j)) → False)))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_old_rk _ msg_new_rk _ msg_next_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h1).elim

private theorem law_NoConsecutiveReceivingPhasesA2 : Models sourceTheory.sig (actionsTrace witness) Proposal.NoConsecutiveReceivingPhasesA2.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_old_rk : Message), InDomain sourceTheory.sig .msg msg_old_rk → (∀ (msg_new_rk : Message), InDomain sourceTheory.sig .msg msg_new_rk → (∀ (msg_next_rk : Message), InDomain sourceTheory.sig .msg msg_next_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateDynamicStateA_Receiver_OOO" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_old_rk, cls msg_new_rk] time_i) ∧ (observed "UpdateDynamicStateA_Receiver" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_new_rk, cls msg_next_rk] time_j)) → False)))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_old_rk _ msg_new_rk _ msg_next_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_NoConsecutiveReceivingPhasesA3 : Models sourceTheory.sig (actionsTrace witness) Proposal.NoConsecutiveReceivingPhasesA3.deep := by
  intro θ _
  change (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_old_rk : Message), InDomain sourceTheory.sig .msg msg_old_rk → (∀ (msg_new_rk : Message), InDomain sourceTheory.sig .msg msg_new_rk → (∀ (msg_next_rk : Message), InDomain sourceTheory.sig .msg msg_next_rk → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateDynamicStateA_Receiver_OOO" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_old_rk, cls msg_new_rk] time_i) ∧ (observed "UpdateDynamicStateA_Receiver_OOO" [cls msg_sid, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_new_rk, cls msg_next_rk] time_j)) → False)))))))))))
  intro msg_sid _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_old_rk _ msg_new_rk _ msg_next_rk _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_OutOfOrderA : Models sourceTheory.sig (actionsTrace witness) Proposal.OutOfOrderA.deep := by
  intro θ _
  change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_sid3 : Message), InDomain sourceTheory.sig .msg msg_sid3 → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_rk1 : Message), InDomain sourceTheory.sig .msg msg_rk1 → (∀ (msg_rk2 : Message), InDomain sourceTheory.sig .msg msg_rk2 → (∀ (msg_rk3 : Message), InDomain sourceTheory.sig .msg msg_rk3 → (∀ (msg_rk4 : Message), InDomain sourceTheory.sig .msg msg_rk4 → (∀ (msg_rk5 : Message), InDomain sourceTheory.sig .msg msg_rk5 → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), (∀ (time_l : Rat), ((((((((observed "CreateDynamicState" [cls msg_sid1, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk1] time_i) ∧ (observed "CreateDynamicState" [cls msg_sid2, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk2] time_j)) ∧ (time_i < time_j)) ∧ (observed "CreateDynamicState" [cls msg_sid3, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk3] time_k)) ∧ (time_j < time_k)) ∧ (observed "UpdateDynamicStateA_Receiver_OOO" [cls msg_sid1, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk4, cls msg_rk5] time_l)) ∧ (time_k < time_l)) → False)))))))))))))))))
  intro msg_sid1 _ msg_sid2 _ msg_sid3 _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_rk1 _ msg_rk2 _ msg_rk3 _ msg_rk4 _ msg_rk5 _ time_i time_j time_k time_l
  rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact (absent (steps := witness) (f := _) (by rfl) h5).elim

private theorem law_OutOfOrderB : Models sourceTheory.sig (actionsTrace witness) Proposal.OutOfOrderB.deep := by
  intro θ _
  change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_sid3 : Message), InDomain sourceTheory.sig .msg msg_sid3 → (∀ (msg_uidA : Message), InDomain sourceTheory.sig .msg msg_uidA → (∀ (msg_idA : Message), InDomain sourceTheory.sig .msg msg_idA → (∀ (msg_uidB : Message), InDomain sourceTheory.sig .msg msg_uidB → (∀ (msg_idB : Message), InDomain sourceTheory.sig .msg msg_idB → (∀ (msg_rk1 : Message), InDomain sourceTheory.sig .msg msg_rk1 → (∀ (msg_rk2 : Message), InDomain sourceTheory.sig .msg msg_rk2 → (∀ (msg_rk3 : Message), InDomain sourceTheory.sig .msg msg_rk3 → (∀ (msg_rk4 : Message), InDomain sourceTheory.sig .msg msg_rk4 → (∀ (msg_rk5 : Message), InDomain sourceTheory.sig .msg msg_rk5 → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), (∀ (time_l : Rat), ((((((((observed "CreateDynamicState" [cls msg_sid1, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk1] time_i) ∧ (observed "CreateDynamicState" [cls msg_sid2, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk2] time_j)) ∧ (time_i < time_j)) ∧ (observed "CreateDynamicState" [cls msg_sid3, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk3] time_k)) ∧ (time_j < time_k)) ∧ (observed "UpdateDynamicStateB_Receiver_OOO" [cls msg_sid1, cls msg_uidA, cls msg_idA, cls msg_uidB, cls msg_idB, cls msg_rk4, cls msg_rk5] time_l)) ∧ (time_k < time_l)) → False)))))))))))))))))
  intro msg_sid1 _ msg_sid2 _ msg_sid3 _ msg_uidA _ msg_idA _ msg_uidB _ msg_idB _ msg_rk1 _ msg_rk2 _ msg_rk3 _ msg_rk4 _ msg_rk5 _ time_i time_j time_k time_l
  rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact (absent (steps := witness) (f := _) (by rfl) h5).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTrace witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [Proposal.SingleDevicePerUser.deep, Proposal.NoConsecutiveSendingPhasesA.deep, Proposal.NoConsecutiveReceivingPhasesB.deep, Proposal.NoConsecutiveSendingPhasesB.deep, Proposal.NoConsecutiveReceivingPhasesA.deep, Proposal.SingleCompromiseForSameKeyMaterial.deep, Proposal.StaticStateLossTerminatesDynamicStateA.deep, Proposal.StaticStateLossTerminatesDynamicStateB.deep, Proposal.SequentialSessions_Sending.deep, Proposal.SequentialSessions_Receiving.deep, Proposal.NoConsecutiveReceivingPhasesB1.deep, Proposal.NoConsecutiveReceivingPhasesB2.deep, Proposal.NoConsecutiveReceivingPhasesB3.deep, Proposal.NoConsecutiveReceivingPhasesA1.deep, Proposal.NoConsecutiveReceivingPhasesA2.deep, Proposal.NoConsecutiveReceivingPhasesA3.deep, Proposal.OutOfOrderA.deep, Proposal.OutOfOrderB.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_SingleDevicePerUser
  · exact law_NoConsecutiveSendingPhasesA
  · exact law_NoConsecutiveReceivingPhasesB
  · exact law_NoConsecutiveSendingPhasesB
  · exact law_NoConsecutiveReceivingPhasesA
  · exact law_SingleCompromiseForSameKeyMaterial
  · exact law_StaticStateLossTerminatesDynamicStateA
  · exact law_StaticStateLossTerminatesDynamicStateB
  · exact law_SequentialSessions_Sending
  · exact law_SequentialSessions_Receiving
  · exact law_NoConsecutiveReceivingPhasesB1
  · exact law_NoConsecutiveReceivingPhasesB2
  · exact law_NoConsecutiveReceivingPhasesB3
  · exact law_NoConsecutiveReceivingPhasesA1
  · exact law_NoConsecutiveReceivingPhasesA2
  · exact law_NoConsecutiveReceivingPhasesA3
  · exact law_OutOfOrderA
  · exact law_OutOfOrderB

theorem proof : Proposal.SANITY_DynamicStateLossBPossible := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m6.term, m6.built, m7.term, m7.built, m8.term, m8.built, m9.term, m9.built, m10.term, m10.built, m2.term, m2.built, m4.term, m4.built, m11.term, m11.built, 14, 15, 17, 18, 19,
    ⟨⟨⟨⟨⟨14, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨15, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩, ⟨17, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩, ⟨18, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩, ⟨19, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩⟩

#tamarin_check_axioms proof

end Proposal.SANITY_DynamicStateLossBPossible

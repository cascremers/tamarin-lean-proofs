import TamarinDyLean.ProtocolProofs.GroundSingle
import External.double_ratchet_clone_detection.double_ratchet.ReplaySetup
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.FreeMessages
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace double_ratchet.can_receive_message
open Tamarin.Semantics GroundExecution
open double_ratchet

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := double_ratchet.deep

private theorem ok : TamarinDyLean.SigOK sourceTheory.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem separate (a b : Message) (ha : TamarinDyLean.freeMessage sourceTheory.sig a = true)
    (hb : TamarinDyLean.freeMessage sourceTheory.sig b = true) (different : a ≠ b) :
    Msg.cls sourceTheory.sig.equations a ≠ Msg.cls sourceTheory.sig.equations b :=
  fun eq => different (TamarinDyLean.freeMessage_injective ok (by decide) ha hb eq)

private def m0 : Value sourceTheory.sig := .pub "INIT_INITIALIZER"
private def m1 : Value sourceTheory.sig := .pub "INIT_RESPONDER"
private def m2 : Value sourceTheory.sig := .pub "1"
private def m3 : Value sourceTheory.sig := .pub "RK"
private def m4 : Value sourceTheory.sig := .pub "NULL"
private def m5 : Value sourceTheory.sig := .app "KDF" [m2, m3, m4] (by decide)
private def m6 : Value sourceTheory.sig := .app "h" [m5] (by decide)
private def m7 : Value sourceTheory.sig := .pub "g"
private def m8 : Value sourceTheory.sig := .fresh 4
private def m9 : Value sourceTheory.sig := .app "exp" [m7, m8] (by decide)
private def m10 : Value sourceTheory.sig := .pub "CONSTANT"
private def m11 : Value sourceTheory.sig := .app "KDF" [m2, m10, m4] (by decide)
private def m12 : Value sourceTheory.sig := .pub "0"
private def m13 : Value sourceTheory.sig := .app "union" [m12, m12] (by decide)
private def m14 : Value sourceTheory.sig := .fresh 7
private def m15 : Value sourceTheory.sig := .app "exp" [m7, m14] (by decide)
private def m16 : Value sourceTheory.sig := .fresh 9
private def m17 : Value sourceTheory.sig := .app "exp" [m7, m16] (by decide)
private def m18 : Value sourceTheory.sig := .fresh 8
private def m19 : Value sourceTheory.sig := .app "KDF" [m2, m3, m18] (by decide)
private def m20 : Value sourceTheory.sig := .fresh 11
private def m21 : Value sourceTheory.sig := .app "exp" [m7, m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "h" [m19] (by decide)
private def m23 : Value sourceTheory.sig := .fresh 14
private def m24 : Value sourceTheory.sig := .pub "2"
private def m25 : Value sourceTheory.sig := .fresh 13
private def m26 : Value sourceTheory.sig := .app "mult" [m20, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "exp" [m7, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "KDF" [m24, m27, m19] (by decide)
private def m29 : Value sourceTheory.sig := .app "KDF" [m24, m10, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "senc" [m23, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "exp" [m7, m25] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m31, m13] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m30, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "MAC" [m33, m22] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m33, m34] (by decide)
private def m36 : Value sourceTheory.sig := .fresh 0
private def m37 : Value sourceTheory.sig := .fresh 1
private def m38 : Value sourceTheory.sig := .app "exp" [m31, m20] (by decide)
private def m39 : Value sourceTheory.sig := .app "KDF" [m24, m38, m19] (by decide)
private def m40 : Value sourceTheory.sig := .app "KDF" [m24, m10, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "senc" [m23, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m41, m32] (by decide)
private def m43 : Value sourceTheory.sig := .app "MAC" [m42, m22] (by decide)
private def m44 : Value sourceTheory.sig := .fresh 5
private def m45 : Value sourceTheory.sig := .fresh 2

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel)) "union" (by decide +kernel) (by decide +kernel) 24 GroundAC.ordered)
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- CreateUser
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("userID", 0)] },
    fresh sourceTheory 1,
    -- CreateUser
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("userID", 1)] },
    -- AssociateUsers
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("userA", 0), ("userB", 1)] },
    fresh sourceTheory 2,
    fresh sourceTheory 3,
    fresh sourceTheory 4,
    -- CommunicationStartWithPartner
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
      fresh := [("dummyPartnerPrivateKey", 4), ("dummyPrivateKey", 3), ("partner", 1), ("user", 0), ("userThread", 2)],
      messages := [("state", m0)] },
    fresh sourceTheory 5,
    fresh sourceTheory 6,
    fresh sourceTheory 7,
    -- CommunicationStartWithPartner
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
      fresh := [("dummyPartnerPrivateKey", 7), ("dummyPrivateKey", 6), ("partner", 0), ("user", 1), ("userThread", 5)],
      messages := [("state", m1)] },
    fresh sourceTheory 8,
    fresh sourceTheory 9,
    fresh sourceTheory 10,
    -- InitInitiatorStart
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
      fresh := [("initiatorToken", 10), ("oldPrivateKey", 3), ("partner", 1), ("privateKey", 9), ("rk", 8), ("user", 0), ("userThread", 2)],
      messages := [("oldEpochKey", m6), ("oldPartnerPublicKey", m9), ("oldPrevRcvChainKey", m11), ("oldPrevRootKey", m5), ("oldRootKey", m5), ("rcvChainKey", m11), ("rcvCtr", m12), ("sndChainKey", m11), ("sndCtr", m13)] },
    fresh sourceTheory 11,
    fresh sourceTheory 12,
    -- InitResponder
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("oldPrivateKey", 6), ("partner", 0), ("privateKey", 11), ("responderToken", 12), ("user", 1), ("userThread", 5)],
      messages := [("oldEpochKey", m6), ("oldPartnerPublicKey", m15), ("oldPrevRcvChainKey", m11), ("oldPrevRootKey", m5), ("oldRootKey", m5), ("partnerPublicKey", m17), ("rcvChainKey", m11), ("rcvCtr", m12), ("rootKey", m19), ("sndChainKey", m11), ("sndCtr", m13), ("state", m1)] },
    -- InitInitiatorFinish
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
      fresh := [("partner", 1), ("privateKey", 9), ("user", 0), ("userThread", 2)],
      messages := [("oldPartnerPublicKey", m9), ("partnerPublicKey", m21), ("rootKey", m19)] },
    fresh sourceTheory 13,
    fresh sourceTheory 14,
    -- SendStartKeyChainNormal
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
      fresh := [("msgPayload", 14), ("newPrivateKey", 13), ("partner", 1), ("privateKey", 9), ("user", 0), ("userThread", 2)],
      messages := [("epochKey", m22), ("oldDhOut", m3), ("oldRcvChainKey", m4), ("oldSndChainKey", m4), ("partnerPublicKey", m21), ("prevRcvChainKey", m11), ("prevRootKey", m5), ("rcvCtr", m12), ("rk", m18), ("sndCtr", m13)] },
    -- Out_SendStartKeyChainNormal
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
      fresh := [("partner", 1), ("user", 0)],
      messages := [("message", m35)] },
    -- ReceiveStartKeyChain
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
      fresh := [("partner", 0), ("privateKey", 11), ("user", 1), ("userThread", 5)],
      messages := [("epochKey", m22), ("messageMAC", m34), ("msgPayload", m23), ("newPartnerPublicKey", m31), ("oldSndChainKey", m4), ("partnerPublicKey", m17), ("prevRcvChainKey", m11), ("prevRootKey", m5), ("rcvChainKey", m11), ("rcvCtr", m12), ("rootKey", m19), ("sndCtr", m13), ("something", m10)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_AssociateUsers {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AssociateUsers" xs q) :
    (q = 5 ∧ xs = [cls m36.term, cls m37.term]) ∨
    (q = 5 ∧ xs = [cls m37.term, cls m36.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m36.term, m37.term]), (5, [m37.term, m36.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 26 ∧ xs = [cls m34.term, cls m43.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(26, [m34.term, m43.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceivePayload {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceivePayload" xs q) :
    (q = 20 ∧ xs = [cls m44.term, cls m37.term, cls m36.term, cls m19.term]) ∨
    (q = 21 ∧ xs = [cls m45.term, cls m36.term, cls m37.term, cls m19.term]) ∨
    (q = 26 ∧ xs = [cls m44.term, cls m37.term, cls m36.term, cls m23.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m44.term, m37.term, m36.term, m19.term]), (21, [m45.term, m36.term, m37.term, m19.term]), (26, [m44.term, m37.term, m36.term, m23.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_ReceivesMessage {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceivesMessage" xs q) :
    (q = 26 ∧ xs = [cls m44.term, cls m37.term, cls m36.term, cls m42.term, cls m22.term, cls m13.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(26, [m44.term, m37.term, m36.term, m42.term, m22.term, m13.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendPayload {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendPayload" xs q) :
    (q = 17 ∧ xs = [cls m45.term, cls m36.term, cls m37.term, cls m19.term]) ∨
    (q = 20 ∧ xs = [cls m44.term, cls m37.term, cls m36.term, cls m19.term]) ∨
    (q = 24 ∧ xs = [cls m45.term, cls m36.term, cls m37.term, cls m23.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m45.term, m36.term, m37.term, m19.term]), (20, [m44.term, m37.term, m36.term, m19.term]), (24, [m45.term, m36.term, m37.term, m23.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_StartInitialize {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartInitialize" xs q) :
    (q = 17 ∧ xs = [cls m45.term, cls m36.term, cls m37.term, cls m22.term]) ∨
    (q = 20 ∧ xs = [cls m44.term, cls m37.term, cls m36.term, cls m22.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m45.term, m36.term, m37.term, m22.term]), (20, [m44.term, m37.term, m36.term, m22.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem law_at_most_one_association_per_pair_of_users : Models sourceTheory.sig (actionsTrace witness) double_ratchet.at_most_one_association_per_pair_of_users.deep := by
  intro θ _
  change (∀ (msg_userA : Message), InDomain sourceTheory.sig .msg msg_userA → (∀ (msg_userB : Message), InDomain sourceTheory.sig .msg msg_userB → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "AssociateUsers" [cls msg_userA, cls msg_userB] time_i) ∧ (observed "AssociateUsers" [cls msg_userA, cls msg_userB] time_j)) → (time_i = time_j))))))
  intro msg_userA _ msg_userB _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_AssociateUsers h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_AssociateUsers h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m36.term ≠ cls m37.term :=
    separate m36.term m37.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_users_cannot_associate_with_themselves : Models sourceTheory.sig (actionsTrace witness) double_ratchet.users_cannot_associate_with_themselves.deep := by
  intro θ _
  change (∀ (msg_user : Message), InDomain sourceTheory.sig .msg msg_user → (∀ (time_i : Rat), ((observed "AssociateUsers" [cls msg_user, cls msg_user] time_i) → False)))
  intro msg_user _ time_i
  rintro h0
  have rows_h0 := possibilities_AssociateUsers h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m36.term ≠ cls m37.term :=
    separate m36.term m37.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_no_parallel_initializations : Models sourceTheory.sig (actionsTrace witness) double_ratchet.no_parallel_initializations.deep := by
  intro θ _
  change (∀ (msg_userThread1 : Message), InDomain sourceTheory.sig .msg msg_userThread1 → (∀ (msg_userThread2 : Message), InDomain sourceTheory.sig .msg msg_userThread2 → (∀ (msg_user : Message), InDomain sourceTheory.sig .msg msg_user → (∀ (msg_partner : Message), InDomain sourceTheory.sig .msg msg_partner → (∀ (msg_epochKey1 : Message), InDomain sourceTheory.sig .msg msg_epochKey1 → (∀ (msg_epochKey2 : Message), InDomain sourceTheory.sig .msg msg_epochKey2 → (∀ (time_i1 : Rat), (∀ (time_i2 : Rat), (∀ (time_j1 : Rat), (∀ (time_j2 : Rat), (((observed "StartInitialize" [cls msg_userThread1, cls msg_user, cls msg_partner, cls msg_epochKey1] time_i1) ∧ ((observed "StartInitialize" [cls msg_userThread2, cls msg_partner, cls msg_user, cls msg_epochKey1] time_i2) ∧ ((observed "StartInitialize" [cls msg_userThread1, cls msg_user, cls msg_partner, cls msg_epochKey2] time_j1) ∧ ((observed "StartInitialize" [cls msg_userThread2, cls msg_partner, cls msg_user, cls msg_epochKey2] time_j2) ∧ (¬ (EqE sourceTheory.sig.equations msg_epochKey1 msg_epochKey2)))))) → (((time_i1 < time_j1) ∧ ((time_i1 < time_j2) ∧ ((time_i2 < time_j1) ∧ (time_i2 < time_j2)))) ∨ ((time_j1 < time_i1) ∧ ((time_j1 < time_i2) ∧ ((time_j2 < time_i1) ∧ (time_j2 < time_i2))))))))))))))))
  intro msg_userThread1 _ msg_userThread2 _ msg_user _ msg_partner _ msg_epochKey1 _ msg_epochKey2 _ time_i1 time_i2 time_j1 time_j2
  rintro ⟨h0, ⟨h1, ⟨h2, ⟨h3, h4⟩⟩⟩⟩
  have rows_h0 := possibilities_StartInitialize h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_StartInitialize h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have rows_h2 := possibilities_StartInitialize h2
  simp only [List.cons.injEq, and_true] at rows_h2
  have rows_h3 := possibilities_StartInitialize h3
  simp only [List.cons.injEq, and_true] at rows_h3
  have apart0 : cls m36.term ≠ cls m37.term :=
    separate m36.term m37.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m45.term ≠ cls m44.term :=
    separate m45.term m44.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_messages_are_in_order : Models sourceTheory.sig (actionsTrace witness) double_ratchet.messages_are_in_order.deep := by
  intro θ _
  change (∀ (msg_senderThread : Message), InDomain sourceTheory.sig .msg msg_senderThread → (∀ (msg_receiverThread : Message), InDomain sourceTheory.sig .msg msg_receiverThread → (∀ (msg_sender : Message), InDomain sourceTheory.sig .msg msg_sender → (∀ (msg_receiver : Message), InDomain sourceTheory.sig .msg msg_receiver → (∀ (msg_payload1 : Message), InDomain sourceTheory.sig .msg msg_payload1 → (∀ (msg_payload2 : Message), InDomain sourceTheory.sig .msg msg_payload2 → (∀ (time_i1 : Rat), (∀ (time_i2 : Rat), (∀ (time_j1 : Rat), (∀ (time_j2 : Rat), (((time_i1 < time_i2) ∧ ((observed "SendPayload" [cls msg_senderThread, cls msg_sender, cls msg_receiver, cls msg_payload1] time_i1) ∧ ((observed "SendPayload" [cls msg_senderThread, cls msg_sender, cls msg_receiver, cls msg_payload2] time_i2) ∧ ((observed "ReceivePayload" [cls msg_receiverThread, cls msg_receiver, cls msg_sender, cls msg_payload1] time_j1) ∧ (observed "ReceivePayload" [cls msg_receiverThread, cls msg_receiver, cls msg_sender, cls msg_payload2] time_j2))))) → (time_j1 < time_j2))))))))))))
  intro msg_senderThread _ msg_receiverThread _ msg_sender _ msg_receiver _ msg_payload1 _ msg_payload2 _ time_i1 time_i2 time_j1 time_j2
  rintro ⟨h0, ⟨h1, ⟨h2, ⟨h3, h4⟩⟩⟩⟩
  have rows_h1 := possibilities_SendPayload h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have rows_h2 := possibilities_SendPayload h2
  simp only [List.cons.injEq, and_true] at rows_h2
  have rows_h3 := possibilities_ReceivePayload h3
  simp only [List.cons.injEq, and_true] at rows_h3
  have rows_h4 := possibilities_ReceivePayload h4
  simp only [List.cons.injEq, and_true] at rows_h4
  have apart0 : cls m19.term ≠ cls m23.term :=
    separate m19.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m36.term ≠ cls m37.term :=
    separate m36.term m37.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m45.term ≠ cls m44.term :=
    separate m45.term m44.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_equality : Models sourceTheory.sig (actionsTrace witness) double_ratchet.equality.deep := by
  intro θ _ x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

private theorem law_inequality : Models sourceTheory.sig (actionsTrace witness) double_ratchet.inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_y] time_i) → (¬ (EqE sourceTheory.sig.equations msg_x msg_y))))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  rintro h1
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_invalid_mac : Models sourceTheory.sig (actionsTrace witness) double_ratchet.invalid_mac.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "InvalidMAC" [cls msg_x, cls msg_y] time_i) → (¬ (EqE sourceTheory.sig.equations msg_x msg_y))))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  rintro h1
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_detect_low_counters : Models sourceTheory.sig (actionsTrace witness) double_ratchet.detect_low_counters.deep := by
  intro θ _
  change (∀ (msg_currentRcvCtr : Message), InDomain sourceTheory.sig .msg msg_currentRcvCtr → (∀ (msg_inRcvCtr : Message), InDomain sourceTheory.sig .msg msg_inRcvCtr → (∀ (time_i : Rat), ((observed "MessageNumberIsTooLow" [cls msg_currentRcvCtr, cls msg_inRcvCtr] time_i) → (∃ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x ∧ (EqE sourceTheory.sig.equations msg_currentRcvCtr (.app "union" [msg_inRcvCtr, msg_x])))))))
  intro msg_currentRcvCtr _ msg_inRcvCtr _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) («as» := witness) (by decide +kernel) (by decide +kernel) (TamarinDyLean.fresh_cls_inj ok), ?_⟩
  intro r hr
  change r ∈ [double_ratchet.at_most_one_association_per_pair_of_users.deep, double_ratchet.users_cannot_associate_with_themselves.deep, double_ratchet.no_parallel_initializations.deep, double_ratchet.messages_are_in_order.deep, double_ratchet.equality.deep, double_ratchet.inequality.deep, double_ratchet.invalid_mac.deep, double_ratchet.detect_low_counters.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_at_most_one_association_per_pair_of_users
  · exact law_users_cannot_associate_with_themselves
  · exact law_no_parallel_initializations
  · exact law_messages_are_in_order
  · exact law_equality
  · exact law_inequality
  · exact law_invalid_mac
  · exact law_detect_low_counters

theorem proof : double_ratchet.can_receive_message := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m44.term, m44.built, m37.term, m37.built, m36.term, m36.built, m33.term, m33.built, m22.term, m22.built, m13.term, m13.built, 26,
    hasAction_sound (i := 25) (rep := rep) («as» := witness) (name := "ReceivesMessage")
      (args := [m44.term, m37.term, m36.term, m33.term, m22.term, m13.term]) (by decide +kernel)⟩

#tamarin_check_axioms proof

end double_ratchet.can_receive_message

import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Trace
import TamarinDyLean.ProtocolProofs.GroundAC

namespace spdm_kex.can_reach_ke_req_init
open Tamarin.Semantics GroundExecution
open spdm_kex

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := spdm_kex.deep

private def m0 : Value sourceTheory.sig := .pub "?version"
private def m1 : Value sourceTheory.sig := .pub "Version"
private def m2 : Value sourceTheory.sig := .pub "?VR"
private def m3 : Value sourceTheory.sig := .app "pair" [m1, m2] (by decide)
private def m4 : Value sourceTheory.sig := .pub "?C"
private def m5 : Value sourceTheory.sig := .pub "?v1"
private def m6 : Value sourceTheory.sig := .pub "?v2"
private def m7 : Value sourceTheory.sig := .app "pair" [m5, m6] (by decide)
private def m8 : Value sourceTheory.sig := .pub "?a1"
private def m9 : Value sourceTheory.sig := .pub "?a2"
private def m10 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m11 : Value sourceTheory.sig := .pub "?CR.1"
private def m12 : Value sourceTheory.sig := .pub "?v1.1"
private def m13 : Value sourceTheory.sig := .pub "?v2.1"
private def m14 : Value sourceTheory.sig := .app "pair" [m12, m13] (by decide)
private def m15 : Value sourceTheory.sig := .pub "?a1.1"
private def m16 : Value sourceTheory.sig := .pub "?a2.1"
private def m17 : Value sourceTheory.sig := .app "pair" [m15, m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "?ax"
private def m19 : Value sourceTheory.sig := .pub "Algorithms"
private def m20 : Value sourceTheory.sig := .app "pair" [m0, m18] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m19, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "?CR"
private def m23 : Value sourceTheory.sig := .pub "Capabilities"
private def m24 : Value sourceTheory.sig := .app "pair" [m0, m22] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)
private def m26 : Value sourceTheory.sig := .pub "NULL"
private def m27 : Value sourceTheory.sig := .app "pair" [m19, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m23, m26] (by decide)
private def m29 : Value sourceTheory.sig := .pub "Get_Version"
private def m30 : Value sourceTheory.sig := .pub "1"
private def m31 : Value sourceTheory.sig := .app "pair" [m29, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m29, m31] (by decide)
private def m33 : Value sourceTheory.sig := .pub "Negotiate_Algorithms"
private def m34 : Value sourceTheory.sig := .app "pair" [m33, m26] (by decide)
private def m35 : Value sourceTheory.sig := .app "union" [m32, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "union" [m28, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "union" [m27, m36] (by decide)
private def m38 : Value sourceTheory.sig := .pub "Get_Capabilities"
private def m39 : Value sourceTheory.sig := .app "pair" [m0, m4] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m38, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m38, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m1, m3] (by decide)
private def m43 : Value sourceTheory.sig := .app "union" [m32, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "union" [m41, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "union" [m27, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m23, m25] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m0, m10] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m33, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m33, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "union" [m49, m42] (by decide)
private def m51 : Value sourceTheory.sig := .app "union" [m32, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "union" [m41, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "union" [m46, m52] (by decide)
private def m54 : Value sourceTheory.sig := .fresh 49
private def m55 : Value sourceTheory.sig := .app "pk" [m54] (by decide)
private def m56 : Value sourceTheory.sig := .fresh 26
private def m57 : Value sourceTheory.sig := .app "pair" [m56, m55] (by decide)
private def m58 : Value sourceTheory.sig := .fresh 44
private def m59 : Value sourceTheory.sig := .app "sign" [m57, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m55, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m19, m21] (by decide)
private def m62 : Value sourceTheory.sig := .app "union" [m61, m53] (by decide)
private def m63 : Value sourceTheory.sig := .app "h" [m59] (by decide)
private def m64 : Value sourceTheory.sig := .pub "Finish"
private def m65 : Value sourceTheory.sig := .app "pair" [m64, m26] (by decide)
private def m66 : Value sourceTheory.sig := .pub "Finish_Rsp"
private def m67 : Value sourceTheory.sig := .app "pair" [m66, m26] (by decide)
private def m68 : Value sourceTheory.sig := .pub "Key_Exchange_Resp"
private def m69 : Value sourceTheory.sig := .app "pair" [m68, m26] (by decide)
private def m70 : Value sourceTheory.sig := .app "union" [m67, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "union" [m65, m70] (by decide)
private def m72 : Value sourceTheory.sig := .fresh 32
private def m73 : Value sourceTheory.sig := .fresh 20
private def m74 : Value sourceTheory.sig := .fresh 57
private def m75 : Value sourceTheory.sig := .fresh 63

private def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 32
    (fun x y => decide (List.idxOf x [m0.term, m1.term, m2.term, m3.term, m4.term, m5.term, m6.term, m7.term, m8.term, m9.term, m10.term, m11.term, m12.term, m13.term, m14.term, m15.term, m16.term, m17.term, m18.term, m19.term, m20.term, m21.term, m22.term, m23.term, m24.term, m25.term, m26.term, m27.term, m28.term, m29.term, m30.term, m31.term, m32.term, m33.term, m34.term, m35.term, m36.term, m37.term, m38.term, m39.term, m40.term, m41.term, m42.term, m43.term, m44.term, m45.term, m46.term, m47.term, m48.term, m49.term, m50.term, m51.term, m52.term, m53.term, m54.term, m55.term, m56.term, m57.term, m58.term, m59.term, m60.term, m61.term, m62.term, m63.term, m64.term, m65.term, m66.term, m67.term, m68.term, m69.term, m70.term, m71.term, m72.term, m73.term, m74.term, m75.term] ≤ List.idxOf y [m0.term, m1.term, m2.term, m3.term, m4.term, m5.term, m6.term, m7.term, m8.term, m9.term, m10.term, m11.term, m12.term, m13.term, m14.term, m15.term, m16.term, m17.term, m18.term, m19.term, m20.term, m21.term, m22.term, m23.term, m24.term, m25.term, m26.term, m27.term, m28.term, m29.term, m30.term, m31.term, m32.term, m33.term, m34.term, m35.term, m36.term, m37.term, m38.term, m39.term, m40.term, m41.term, m42.term, m43.term, m44.term, m45.term, m46.term, m47.term, m48.term, m49.term, m50.term, m51.term, m52.term, m53.term, m54.term, m55.term, m56.term, m57.term, m58.term, m59.term, m60.term, m61.term, m62.term, m63.term, m64.term, m65.term, m66.term, m67.term, m68.term, m69.term, m70.term, m71.term, m72.term, m73.term, m74.term, m75.term]))).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?version",
    send sourceTheory m0,
    publicName sourceTheory "Version",
    publicName sourceTheory "?VR",
    construct sourceTheory "pair" [m1, m2] (by decide +kernel),
    send sourceTheory m3,
    publicName sourceTheory "?C",
    send sourceTheory m4,
    publicName sourceTheory "?v1",
    publicName sourceTheory "?v2",
    construct sourceTheory "pair" [m5, m6] (by decide +kernel),
    send sourceTheory m7,
    publicName sourceTheory "?a1",
    publicName sourceTheory "?a2",
    construct sourceTheory "pair" [m8, m9] (by decide +kernel),
    send sourceTheory m10,
    publicName sourceTheory "?CR.1",
    send sourceTheory m11,
    publicName sourceTheory "?v1.1",
    publicName sourceTheory "?v2.1",
    construct sourceTheory "pair" [m12, m13] (by decide +kernel),
    send sourceTheory m14,
    publicName sourceTheory "?a1.1",
    publicName sourceTheory "?a2.1",
    construct sourceTheory "pair" [m15, m16] (by decide +kernel),
    send sourceTheory m17,
    publicName sourceTheory "Algorithms",
    publicName sourceTheory "?ax",
    construct sourceTheory "pair" [m0, m18] (by decide +kernel),
    construct sourceTheory "pair" [m19, m20] (by decide +kernel),
    send sourceTheory m21,
    publicName sourceTheory "Capabilities",
    publicName sourceTheory "?CR",
    construct sourceTheory "pair" [m0, m22] (by decide +kernel),
    construct sourceTheory "pair" [m23, m24] (by decide +kernel),
    send sourceTheory m25,
    fresh sourceTheory 20,
    fresh sourceTheory 21,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 21), ("oid", 20)],
        messages := [("a1", m8), ("a2", m9), ("capabilities", m4), ("v1", m5), ("v2", m6)] },
    fresh sourceTheory 26,
    fresh sourceTheory 27,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 27), ("oid", 26)],
        messages := [("a1", m15), ("a2", m16), ("capabilities", m11), ("v1", m12), ("v2", m13)] },
    fresh sourceTheory 32,
    -- I_Version_FirstRequest
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("oid", 20), ("oidR", 26), ("tid", 32)],
        messages := [("A", m10), ("AR", m17), ("C", m4), ("CR", m11), ("V", m7), ("VR", m14)] },
    -- I_Capabilities_Request
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("oid", 20), ("oidR", 26), ("tid", 32)],
        messages := [("A", m10), ("C", m4), ("V", m7), ("VCATranscript", m37), ("VR", m2), ("optionsTranscript", m26), ("trash1", m26), ("trash2", m26), ("vx", m0)] },
    -- I_Algorithms_Request
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("oid", 20), ("oidR", 26), ("tid", 32)],
        messages := [("A", m10), ("C", m4), ("CR", m22), ("V", m7), ("VCATranscript", m45), ("optionsTranscript", m26), ("vx", m0)] },
    -- I_Algorithms_ProcessResponse
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("oid", 20), ("oidR", 26), ("tid", 32)],
        messages := [("A", m10), ("C", m4), ("V", m7), ("VCATranscript", m53), ("ax", m18), ("optionsTranscript", m26), ("vx", m0)] },
    fresh sourceTheory 44,
    -- CreateRootCert
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 44)] },
    fresh sourceTheory 49,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 49), ("oid", 26), ("rootkey", 44)],
        messages := [("A", m17), ("C", m11), ("V", m14)] },
    observe sourceTheory m60,
    send sourceTheory m60,
    fresh sourceTheory 57,
    -- I_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("oidI", 20), ("oidR", 26), ("rootkey", 44), ("sid", 57), ("tidI", 32)],
        messages := [("AI", m10), ("CI", m4), ("VCATranscriptI", m62), ("VI", m7), ("axI", m18), ("digestR", m26), ("in_pkR", m55), ("optionsTranscriptI", m26), ("somePKR", m26), ("version", m0)] },
    fresh sourceTheory 61,
    fresh sourceTheory 62,
    fresh sourceTheory 63,
    -- I_KE_Request
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("initSessionId", 63), ("newPrivKey", 62), ("nonce", 61), ("oidI", 20), ("oidR", 26), ("sid", 57), ("tid", 32)],
        messages := [("VCATrancriptI", m62), ("digestR", m63), ("gke", m26), ("messageTranscript", m71), ("pkR", m55), ("version", m0)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CurrentThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadI" xs q) :
    (q = 44 ∧ xs = [cls m72.term, cls m73.term, cls m56.term]) ∨
    (q = 45 ∧ xs = [cls m72.term, cls m73.term, cls m56.term]) ∨
    (q = 46 ∧ xs = [cls m72.term, cls m73.term, cls m56.term]) ∨
    (q = 47 ∧ xs = [cls m72.term, cls m73.term, cls m56.term]) ∨
    (q = 55 ∧ xs = [cls m72.term, cls m73.term, cls m56.term]) ∨
    (q = 59 ∧ xs = [cls m72.term, cls m73.term, cls m56.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(44, [m72.term, m73.term, m56.term]), (45, [m72.term, m73.term, m56.term]), (46, [m72.term, m73.term, m56.term]), (47, [m72.term, m73.term, m56.term]), (55, [m72.term, m73.term, m56.term]), (59, [m72.term, m73.term, m56.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem possibilities_InitReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitReachVCA" xs q) :
    (q = 47 ∧ xs = [cls m72.term, cls m73.term, cls m56.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(47, [m72.term, m73.term, m56.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OneCert {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneCert" xs q) :
    (q = 51 ∧ xs = [cls m56.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(51, [m56.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RootOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RootOnce" xs q) :
    (q = 49 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(49, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartKeyExchange" xs q) :
    (q = 59 ∧ xs = [cls m74.term, cls m72.term, cls m73.term, cls m56.term, cls m75.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(59, [m74.term, m72.term, m73.term, m56.term, m75.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartThreadI" xs q) :
    (q = 44 ∧ xs = [cls m72.term, cls m73.term, cls m56.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(44, [m72.term, m73.term, m56.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_OneSharedPK : Models sourceTheory.sig (actionsTrace witness) spdm_kex.OneSharedPK.deep := by
  intro θ _
  change (∀ (msg_idI : Message), InDomain sourceTheory.sig .msg msg_idI → (∀ (msg_idR : Message), InDomain sourceTheory.sig .msg msg_idR → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OneSharePK" [cls msg_idI, cls msg_idR] time_i) ∧ (observed "OneSharePK" [cls msg_idI, cls msg_idR] time_j)) → (time_i = time_j))))))
  intro msg_idI _ msg_idR _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_OneCertificate : Models sourceTheory.sig (actionsTrace witness) spdm_kex.OneCertificate.deep := by
  intro θ _
  change (∀ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OneCert" [cls msg_id] time_i) ∧ (observed "OneCert" [cls msg_id] time_j)) → (time_i = time_j)))))
  intro msg_id _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OneCert h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OneCert h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_SingleRootCert : Models sourceTheory.sig (actionsTrace witness) spdm_kex.SingleRootCert.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "RootOnce" [] time_i) ∧ (observed "RootOnce" [] time_j)) → (time_i = time_j))))
  intro time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_RootOnce h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_RootOnce h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_ResUniqueThreadsInit : Models sourceTheory.sig (actionsTrace witness) spdm_kex.ResUniqueThreadsInit.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (msg_oidI2 : Message), InDomain sourceTheory.sig .msg msg_oidI2 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "CurrentThreadI" [cls msg_tid, cls msg_oidI, cls msg_oidR] time_i) ∧ (observed "CurrentThreadI" [cls msg_tid, cls msg_oidI2, cls msg_oidR2] time_j)) → ((EqE sourceTheory.sig.equations msg_oidI msg_oidI2) ∧ (EqE sourceTheory.sig.equations msg_oidR msg_oidR2))))))))))
  intro msg_tid _ msg_oidI _ msg_oidR _ msg_oidI2 _ msg_oidR2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_CurrentThreadI h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_CurrentThreadI h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_ResUniqueThreadsResp : Models sourceTheory.sig (actionsTrace witness) spdm_kex.ResUniqueThreadsResp.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidI2 : Message), InDomain sourceTheory.sig .msg msg_oidI2 → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "CurrentThreadR" [cls msg_tid, cls msg_oidI, cls msg_oidR] time_i) ∧ (observed "CurrentThreadR" [cls msg_tid, cls msg_oidI2, cls msg_oidR2] time_j)) → ((EqE sourceTheory.sig.equations msg_oidR msg_oidR2) ∧ (EqE sourceTheory.sig.equations msg_oidI msg_oidI2))))))))))
  intro msg_tid _ msg_oidI _ msg_oidI2 _ msg_oidR _ msg_oidR2 _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_resetGetVersionInit : Models sourceTheory.sig (actionsTrace witness) spdm_kex.resetGetVersionInit.deep := by
  intro θ _
  change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "StartThreadI" [cls msg_tid1, cls msg_oidI, cls msg_oidR] time_i) ∧ ((observed "StartThreadI" [cls msg_tid2, cls msg_oidI, cls msg_oidR] time_j) ∧ (time_i < time_j))) → (∀ (time_k : Rat), (((observed "CurrentThreadI" [cls msg_tid1, cls msg_oidI, cls msg_oidR] time_k) ∧ (time_j < time_k)) → False)))))))))
  intro msg_tid1 _ msg_tid2 _ msg_oidI _ msg_oidR _ time_i time_j
  rintro ⟨h0, ⟨h1, h2⟩⟩
  intro time_k
  rintro ⟨h3, h4⟩
  have rows_h0 := possibilities_StartThreadI h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_StartThreadI h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have rows_h3 := possibilities_CurrentThreadI h3
  simp only [List.cons.injEq, and_true] at rows_h3
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_updateKey : Models sourceTheory.sig (actionsTrace witness) spdm_kex.updateKey.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_kuid1 : Message), InDomain sourceTheory.sig .msg msg_kuid1 → (∀ (msg_kuid2 : Message), InDomain sourceTheory.sig .msg msg_kuid2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "KeyUpdate" [cls msg_tid, cls msg_sid, cls msg_kuid1] time_i) ∧ ((observed "KeyUpdate" [cls msg_tid, cls msg_sid, cls msg_kuid2] time_j) ∧ (time_i < time_j))) → (∀ (time_k : Rat), (((observed "CurrentKey" [cls msg_tid, cls msg_sid, cls msg_kuid1] time_k) ∧ (time_j < time_k)) → False)))))))))
  intro msg_tid _ msg_sid _ msg_kuid1 _ msg_kuid2 _ time_i time_j
  rintro ⟨h0, ⟨h1, h2⟩⟩
  intro time_k
  rintro ⟨h3, h4⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_singleKeyUpdate : Models sourceTheory.sig (actionsTrace witness) spdm_kex.singleKeyUpdate.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_kuid : Message), InDomain sourceTheory.sig .msg msg_kuid → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_tid, cls msg_sid, cls msg_kuid] time_i) ∧ (observed "OnlyOnce" [cls msg_tid, cls msg_sid, cls msg_kuid] time_j)) → (time_i = time_j)))))))
  intro msg_tid _ msg_sid _ msg_kuid _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_rep_endSession : Models sourceTheory.sig (actionsTrace witness) spdm_kex.rep_endSession.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (time_i : Rat), ((observed "RespEndSession" [cls msg_sid, cls msg_tid, cls msg_oidI, cls msg_oidR] time_i) → (¬ (∃ (time_j : Rat), ((observed "CurrentSesion" [cls msg_tid, cls msg_sid] time_j) ∧ (time_i < time_j))))))))))
  intro msg_tid _ msg_sid _ msg_oidI _ msg_oidR _ time_i
  rintro h0
  rintro ⟨time_j, ⟨h1, h2⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_init_endSession : Models sourceTheory.sig (actionsTrace witness) spdm_kex.init_endSession.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (time_i : Rat), ((observed "InitEndSession" [cls msg_sid, cls msg_tid, cls msg_oidI, cls msg_oidR] time_i) → (¬ (∃ (time_j : Rat), ((observed "CurrentSesion" [cls msg_tid, cls msg_sid] time_j) ∧ (time_i < time_j))))))))))
  intro msg_tid _ msg_sid _ msg_oidI _ msg_oidR _ time_i
  rintro h0
  rintro ⟨time_j, ⟨h1, h2⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_equality : Models sourceTheory.sig (actionsTrace witness) spdm_kex.equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_inequality : Models sourceTheory.sig (actionsTrace witness) spdm_kex.inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_y] time_i) → (¬ (EqE sourceTheory.sig.equations msg_x msg_y))))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  rintro h1
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [spdm_kex.OneSharedPK.deep, spdm_kex.OneCertificate.deep, spdm_kex.SingleRootCert.deep, spdm_kex.ResUniqueThreadsInit.deep, spdm_kex.ResUniqueThreadsResp.deep, spdm_kex.resetGetVersionInit.deep, spdm_kex.updateKey.deep, spdm_kex.singleKeyUpdate.deep, spdm_kex.rep_endSession.deep, spdm_kex.init_endSession.deep, spdm_kex.equality.deep, spdm_kex.inequality.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_OneSharedPK
  · exact law_OneCertificate
  · exact law_SingleRootCert
  · exact law_ResUniqueThreadsInit
  · exact law_ResUniqueThreadsResp
  · exact law_resetGetVersionInit
  · exact law_updateKey
  · exact law_singleKeyUpdate
  · exact law_rep_endSession
  · exact law_init_endSession
  · exact law_equality
  · exact law_inequality

theorem proof : spdm_kex.can_reach_ke_req_init := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m74.term, m74.built, m72.term, m72.built, m73.term, m73.built, m56.term, m56.built, m75.term, m75.built, 47, 59,
    ⟨⟨47, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨59, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(by decide : (47 : Rat) < 59), (by
      change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "InitReachVCA" [cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "InitReachVCA" [cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))
      intro msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_InitReachVCA h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_InitReachVCA h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩

#tamarin_check_axioms proof

end spdm_kex.can_reach_ke_req_init

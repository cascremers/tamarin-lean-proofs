import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Trace
import TamarinDyLean.ProtocolProofs.GroundAC

namespace spdm_kex.can_reach_ke_resp
open Tamarin.Semantics GroundExecution
open spdm_kex

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := spdm_kex.deep

private def m0 : Value sourceTheory.sig := .pub "Get_Version"
private def m1 : Value sourceTheory.sig := .pub "1"
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .pub "?C"
private def m4 : Value sourceTheory.sig := .pub "?v1"
private def m5 : Value sourceTheory.sig := .pub "?v2"
private def m6 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .pub "?a1"
private def m8 : Value sourceTheory.sig := .pub "?a2"
private def m9 : Value sourceTheory.sig := .app "pair" [m7, m8] (by decide)
private def m10 : Value sourceTheory.sig := .pub "?CI.1"
private def m11 : Value sourceTheory.sig := .pub "?v1.1"
private def m12 : Value sourceTheory.sig := .pub "?v2.1"
private def m13 : Value sourceTheory.sig := .app "pair" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .pub "?a1.1"
private def m15 : Value sourceTheory.sig := .pub "?a2.1"
private def m16 : Value sourceTheory.sig := .app "pair" [m14, m15] (by decide)
private def m17 : Value sourceTheory.sig := .pub "?version"
private def m18 : Value sourceTheory.sig := .pub "?CI"
private def m19 : Value sourceTheory.sig := .pub "Get_Capabilities"
private def m20 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m19, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "?nonce"
private def m23 : Value sourceTheory.sig := .pub "?publicKey"
private def m24 : Value sourceTheory.sig := .pub "?initSessionId"
private def m25 : Value sourceTheory.sig := .app "pair" [m22, m23] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m24, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "Get_Key_Exchange"
private def m28 : Value sourceTheory.sig := .app "pair" [m17, m26] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value sourceTheory.sig := .pub "?AI"
private def m31 : Value sourceTheory.sig := .pub "Negotiate_Algorithms"
private def m32 : Value sourceTheory.sig := .app "pair" [m17, m30] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m31, m32] (by decide)
private def m34 : Value sourceTheory.sig := .pub "?ax"
private def m35 : Value sourceTheory.sig := .pub "Algorithms"
private def m36 : Value sourceTheory.sig := .pub "NULL"
private def m37 : Value sourceTheory.sig := .app "pair" [m35, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m0, m2] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m31, m36] (by decide)
private def m40 : Value sourceTheory.sig := .pub "Version"
private def m41 : Value sourceTheory.sig := .app "pair" [m40, m6] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m40, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "union" [m39, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "union" [m38, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "union" [m37, m44] (by decide)
private def m46 : Value sourceTheory.sig := .pub "Capabilities"
private def m47 : Value sourceTheory.sig := .app "pair" [m17, m3] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m46, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m46, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m19, m21] (by decide)
private def m51 : Value sourceTheory.sig := .app "union" [m38, m42] (by decide)
private def m52 : Value sourceTheory.sig := .app "union" [m50, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "union" [m49, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m17, m34] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m35, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m35, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m31, m33] (by decide)
private def m58 : Value sourceTheory.sig := .app "union" [m57, m42] (by decide)
private def m59 : Value sourceTheory.sig := .app "union" [m38, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "union" [m50, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "union" [m49, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "union" [m56, m61] (by decide)
private def m63 : Value sourceTheory.sig := .fresh 22
private def m64 : Value sourceTheory.sig := .fresh 53
private def m65 : Value sourceTheory.sig := .app "pk" [m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m63, m65] (by decide)
private def m67 : Value sourceTheory.sig := .fresh 48
private def m68 : Value sourceTheory.sig := .app "sign" [m66, m67] (by decide)
private def m69 : Value sourceTheory.sig := .pub "Finish"
private def m70 : Value sourceTheory.sig := .app "pair" [m69, m36] (by decide)
private def m71 : Value sourceTheory.sig := .pub "Finish_Rsp"
private def m72 : Value sourceTheory.sig := .app "pair" [m71, m36] (by decide)
private def m73 : Value sourceTheory.sig := .app "union" [m70, m72] (by decide)
private def m74 : Value sourceTheory.sig := .fresh 34
private def m75 : Value sourceTheory.sig := .fresh 28
private def m76 : Value sourceTheory.sig := .fresh 44
private def m77 : Value sourceTheory.sig := .fresh 60

private def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 32
    (fun x y => decide (List.idxOf x [m0.term, m1.term, m2.term, m3.term, m4.term, m5.term, m6.term, m7.term, m8.term, m9.term, m10.term, m11.term, m12.term, m13.term, m14.term, m15.term, m16.term, m17.term, m18.term, m19.term, m20.term, m21.term, m22.term, m23.term, m24.term, m25.term, m26.term, m27.term, m28.term, m29.term, m30.term, m31.term, m32.term, m33.term, m34.term, m35.term, m36.term, m37.term, m38.term, m39.term, m40.term, m41.term, m42.term, m43.term, m44.term, m45.term, m46.term, m47.term, m48.term, m49.term, m50.term, m51.term, m52.term, m53.term, m54.term, m55.term, m56.term, m57.term, m58.term, m59.term, m60.term, m61.term, m62.term, m63.term, m64.term, m65.term, m66.term, m67.term, m68.term, m69.term, m70.term, m71.term, m72.term, m73.term, m74.term, m75.term, m76.term, m77.term] ≤ List.idxOf y [m0.term, m1.term, m2.term, m3.term, m4.term, m5.term, m6.term, m7.term, m8.term, m9.term, m10.term, m11.term, m12.term, m13.term, m14.term, m15.term, m16.term, m17.term, m18.term, m19.term, m20.term, m21.term, m22.term, m23.term, m24.term, m25.term, m26.term, m27.term, m28.term, m29.term, m30.term, m31.term, m32.term, m33.term, m34.term, m35.term, m36.term, m37.term, m38.term, m39.term, m40.term, m41.term, m42.term, m43.term, m44.term, m45.term, m46.term, m47.term, m48.term, m49.term, m50.term, m51.term, m52.term, m53.term, m54.term, m55.term, m56.term, m57.term, m58.term, m59.term, m60.term, m61.term, m62.term, m63.term, m64.term, m65.term, m66.term, m67.term, m68.term, m69.term, m70.term, m71.term, m72.term, m73.term, m74.term, m75.term, m76.term, m77.term]))).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "Get_Version",
    publicName sourceTheory "1",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    send sourceTheory m2,
    publicName sourceTheory "?C",
    send sourceTheory m3,
    publicName sourceTheory "?v1",
    publicName sourceTheory "?v2",
    construct sourceTheory "pair" [m4, m5] (by decide +kernel),
    send sourceTheory m6,
    publicName sourceTheory "?a1",
    publicName sourceTheory "?a2",
    construct sourceTheory "pair" [m7, m8] (by decide +kernel),
    send sourceTheory m9,
    publicName sourceTheory "?CI.1",
    send sourceTheory m10,
    publicName sourceTheory "?v1.1",
    publicName sourceTheory "?v2.1",
    construct sourceTheory "pair" [m11, m12] (by decide +kernel),
    send sourceTheory m13,
    publicName sourceTheory "?a1.1",
    publicName sourceTheory "?a2.1",
    construct sourceTheory "pair" [m14, m15] (by decide +kernel),
    send sourceTheory m16,
    publicName sourceTheory "Get_Capabilities",
    publicName sourceTheory "?version",
    publicName sourceTheory "?CI",
    construct sourceTheory "pair" [m17, m18] (by decide +kernel),
    construct sourceTheory "pair" [m19, m20] (by decide +kernel),
    send sourceTheory m21,
    publicName sourceTheory "Get_Key_Exchange",
    publicName sourceTheory "?initSessionId",
    publicName sourceTheory "?nonce",
    publicName sourceTheory "?publicKey",
    construct sourceTheory "pair" [m22, m23] (by decide +kernel),
    construct sourceTheory "pair" [m24, m25] (by decide +kernel),
    construct sourceTheory "pair" [m17, m26] (by decide +kernel),
    construct sourceTheory "pair" [m27, m28] (by decide +kernel),
    send sourceTheory m29,
    publicName sourceTheory "Negotiate_Algorithms",
    publicName sourceTheory "?AI",
    construct sourceTheory "pair" [m17, m30] (by decide +kernel),
    construct sourceTheory "pair" [m31, m32] (by decide +kernel),
    send sourceTheory m33,
    publicName sourceTheory "?ax",
    send sourceTheory m34,
    fresh sourceTheory 22,
    fresh sourceTheory 23,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 23), ("oid", 22)],
        messages := [("a1", m7), ("a2", m8), ("capabilities", m3), ("v1", m4), ("v2", m5)] },
    fresh sourceTheory 28,
    fresh sourceTheory 29,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 29), ("oid", 28)],
        messages := [("a1", m14), ("a2", m15), ("capabilities", m10), ("v1", m11), ("v2", m12)] },
    fresh sourceTheory 34,
    -- R_Version_FirstResponse
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("oid", 22), ("oidI", 28), ("tid", 34)],
        messages := [("A", m9), ("AI", m16), ("C", m3), ("CI", m10), ("V", m6), ("VI", m13)] },
    -- R_Capabilities_Response
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("oid", 22), ("oidI", 28), ("tid", 34)],
        messages := [("A", m9), ("C", m3), ("CI", m18), ("V", m6), ("VCATranscript", m45), ("optionsTranscript", m36), ("vx", m17)] },
    -- R_Algorithms_Response
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("oid", 22), ("oidI", 28), ("tid", 34)],
        messages := [("A", m9), ("AI", m30), ("C", m3), ("V", m6), ("VCATranscript", m53), ("ax", m34), ("optionsTranscript", m36), ("vx", m17)] },
    fresh sourceTheory 44,
    -- R_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("oidI", 28), ("oidR", 22), ("sid", 44), ("tidR", 34)],
        messages := [("AR", m9), ("CR", m3), ("VCATranscriptR", m62), ("VR", m6), ("axR", m34), ("digestI", m36), ("optionsTranscriptR", m36), ("pubKI", m36), ("version", m17)] },
    fresh sourceTheory 48,
    -- CreateRootCert
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 48)] },
    fresh sourceTheory 53,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 53), ("oid", 22), ("rootkey", 48)],
        messages := [("A", m9), ("C", m3), ("V", m6)] },
    fresh sourceTheory 59,
    fresh sourceTheory 60,
    fresh sourceTheory 61,
    -- R_KE_Response
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("ltkR", 53), ("oidI", 28), ("oidR", 22), ("respNonce", 59), ("respPrivKey", 61), ("respSessionId", 60), ("sid", 44), ("tidR", 34)],
        messages := [("VCATrancript", m62), ("certR", m68), ("gke", m36), ("initSessionId", m24), ("ker", m36), ("messageTranscript", m73), ("nonce", m22), ("publicKey", m23), ("somedigestI", m36), ("somepkI", m36), ("version", m17)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CurrentThreadR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadR" xs q) :
    (q = 54 ∧ xs = [cls m74.term, cls m75.term, cls m63.term]) ∨
    (q = 55 ∧ xs = [cls m74.term, cls m75.term, cls m63.term]) ∨
    (q = 56 ∧ xs = [cls m74.term, cls m75.term, cls m63.term]) ∨
    (q = 58 ∧ xs = [cls m74.term, cls m75.term, cls m63.term]) ∨
    (q = 66 ∧ xs = [cls m74.term, cls m75.term, cls m63.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(54, [m74.term, m75.term, m63.term]), (55, [m74.term, m75.term, m63.term]), (56, [m74.term, m75.term, m63.term]), (58, [m74.term, m75.term, m63.term]), (66, [m74.term, m75.term, m63.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_OneCert {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneCert" xs q) :
    (q = 62 ∧ xs = [cls m63.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(62, [m63.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespReachVCA" xs q) :
    (q = 56 ∧ xs = [cls m74.term, cls m75.term, cls m63.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(56, [m74.term, m75.term, m63.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RootOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RootOnce" xs q) :
    (q = 60 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(60, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendKEResponse {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendKEResponse" xs q) :
    (q = 66 ∧ xs = [cls m76.term, cls m74.term, cls m75.term, cls m63.term, cls m77.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(66, [m76.term, m74.term, m75.term, m63.term, m77.term])] at hr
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
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_ResUniqueThreadsResp : Models sourceTheory.sig (actionsTrace witness) spdm_kex.ResUniqueThreadsResp.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidI2 : Message), InDomain sourceTheory.sig .msg msg_oidI2 → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "CurrentThreadR" [cls msg_tid, cls msg_oidI, cls msg_oidR] time_i) ∧ (observed "CurrentThreadR" [cls msg_tid, cls msg_oidI2, cls msg_oidR2] time_j)) → ((EqE sourceTheory.sig.equations msg_oidR msg_oidR2) ∧ (EqE sourceTheory.sig.equations msg_oidI msg_oidI2))))))))))
  intro msg_tid _ msg_oidI _ msg_oidI2 _ msg_oidR _ msg_oidR2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_CurrentThreadR h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_CurrentThreadR h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_resetGetVersionInit : Models sourceTheory.sig (actionsTrace witness) spdm_kex.resetGetVersionInit.deep := by
  intro θ _
  change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "StartThreadI" [cls msg_tid1, cls msg_oidI, cls msg_oidR] time_i) ∧ ((observed "StartThreadI" [cls msg_tid2, cls msg_oidI, cls msg_oidR] time_j) ∧ (time_i < time_j))) → (∀ (time_k : Rat), (((observed "CurrentThreadI" [cls msg_tid1, cls msg_oidI, cls msg_oidR] time_k) ∧ (time_j < time_k)) → False)))))))))
  intro msg_tid1 _ msg_tid2 _ msg_oidI _ msg_oidR _ time_i time_j
  rintro ⟨h0, ⟨h1, h2⟩⟩
  intro time_k
  rintro ⟨h3, h4⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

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

theorem proof : spdm_kex.can_reach_ke_resp := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m76.term, m76.built, m74.term, m74.built, m75.term, m75.built, m63.term, m63.built, m77.term, m77.built, 56, 66,
    ⟨⟨56, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩, ⟨⟨66, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(by decide : (56 : Rat) < 66), (by
      change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oidI1 : Message), InDomain sourceTheory.sig .msg msg_oidI1 → (∀ (msg_oidI2 : Message), InDomain sourceTheory.sig .msg msg_oidI2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "RespReachVCA" [cls msg_tid1, cls msg_oidI1, cls msg_oidR1] time_x) ∧ (observed "RespReachVCA" [cls msg_tid2, cls msg_oidI2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))
      intro msg_tid1 _ msg_tid2 _ msg_oidI1 _ msg_oidI2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_RespReachVCA h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_RespReachVCA h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩

#tamarin_check_axioms proof

end spdm_kex.can_reach_ke_resp

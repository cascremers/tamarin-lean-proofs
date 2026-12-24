import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Trace
import TamarinDyLean.ProtocolProofs.GroundAC

namespace spdm_kex.can_reach_VCA_resp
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
private def m17 : Value sourceTheory.sig := .pub "?vx"
private def m18 : Value sourceTheory.sig := .pub "?AI"
private def m19 : Value sourceTheory.sig := .pub "Negotiate_Algorithms"
private def m20 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m19, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "?ax"
private def m23 : Value sourceTheory.sig := .pub "?CI"
private def m24 : Value sourceTheory.sig := .pub "Get_Capabilities"
private def m25 : Value sourceTheory.sig := .app "pair" [m17, m23] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m24, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "Algorithms"
private def m28 : Value sourceTheory.sig := .pub "NULL"
private def m29 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m0, m2] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m19, m28] (by decide)
private def m32 : Value sourceTheory.sig := .pub "Version"
private def m33 : Value sourceTheory.sig := .app "pair" [m32, m6] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m32, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "union" [m31, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "union" [m30, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "union" [m29, m36] (by decide)
private def m38 : Value sourceTheory.sig := .pub "Capabilities"
private def m39 : Value sourceTheory.sig := .app "pair" [m17, m3] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m38, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m38, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m24, m26] (by decide)
private def m43 : Value sourceTheory.sig := .app "union" [m30, m34] (by decide)
private def m44 : Value sourceTheory.sig := .app "union" [m42, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "union" [m41, m44] (by decide)
private def m46 : Value sourceTheory.sig := .fresh 32
private def m47 : Value sourceTheory.sig := .fresh 26
private def m48 : Value sourceTheory.sig := .fresh 20

private def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 32
    (fun x y => decide (List.idxOf x [m0.term, m1.term, m2.term, m3.term, m4.term, m5.term, m6.term, m7.term, m8.term, m9.term, m10.term, m11.term, m12.term, m13.term, m14.term, m15.term, m16.term, m17.term, m18.term, m19.term, m20.term, m21.term, m22.term, m23.term, m24.term, m25.term, m26.term, m27.term, m28.term, m29.term, m30.term, m31.term, m32.term, m33.term, m34.term, m35.term, m36.term, m37.term, m38.term, m39.term, m40.term, m41.term, m42.term, m43.term, m44.term, m45.term, m46.term, m47.term, m48.term] ≤ List.idxOf y [m0.term, m1.term, m2.term, m3.term, m4.term, m5.term, m6.term, m7.term, m8.term, m9.term, m10.term, m11.term, m12.term, m13.term, m14.term, m15.term, m16.term, m17.term, m18.term, m19.term, m20.term, m21.term, m22.term, m23.term, m24.term, m25.term, m26.term, m27.term, m28.term, m29.term, m30.term, m31.term, m32.term, m33.term, m34.term, m35.term, m36.term, m37.term, m38.term, m39.term, m40.term, m41.term, m42.term, m43.term, m44.term, m45.term, m46.term, m47.term, m48.term]))).representatives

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
    publicName sourceTheory "Negotiate_Algorithms",
    publicName sourceTheory "?vx",
    publicName sourceTheory "?AI",
    construct sourceTheory "pair" [m17, m18] (by decide +kernel),
    construct sourceTheory "pair" [m19, m20] (by decide +kernel),
    send sourceTheory m21,
    publicName sourceTheory "?ax",
    send sourceTheory m22,
    publicName sourceTheory "Get_Capabilities",
    publicName sourceTheory "?CI",
    construct sourceTheory "pair" [m17, m23] (by decide +kernel),
    construct sourceTheory "pair" [m24, m25] (by decide +kernel),
    send sourceTheory m26,
    fresh sourceTheory 20,
    fresh sourceTheory 21,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 21), ("oid", 20)],
        messages := [("a1", m7), ("a2", m8), ("capabilities", m3), ("v1", m4), ("v2", m5)] },
    fresh sourceTheory 26,
    fresh sourceTheory 27,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 27), ("oid", 26)],
        messages := [("a1", m14), ("a2", m15), ("capabilities", m10), ("v1", m11), ("v2", m12)] },
    fresh sourceTheory 32,
    -- R_Version_FirstResponse
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("oid", 20), ("oidI", 26), ("tid", 32)],
        messages := [("A", m9), ("AI", m16), ("C", m3), ("CI", m10), ("V", m6), ("VI", m13)] },
    -- R_Capabilities_Response
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("oid", 20), ("oidI", 26), ("tid", 32)],
        messages := [("A", m9), ("C", m3), ("CI", m23), ("V", m6), ("VCATranscript", m37), ("optionsTranscript", m28), ("vx", m17)] },
    -- R_Algorithms_Response
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("oid", 20), ("oidI", 26), ("tid", 32)],
        messages := [("A", m9), ("AI", m18), ("C", m3), ("V", m6), ("VCATranscript", m45), ("ax", m22), ("optionsTranscript", m28), ("vx", m17)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CurrentThreadR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadR" xs q) :
    (q = 45 ∧ xs = [cls m46.term, cls m47.term, cls m48.term]) ∨
    (q = 46 ∧ xs = [cls m46.term, cls m47.term, cls m48.term]) ∨
    (q = 47 ∧ xs = [cls m46.term, cls m47.term, cls m48.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(45, [m46.term, m47.term, m48.term]), (46, [m46.term, m47.term, m48.term]), (47, [m46.term, m47.term, m48.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_RespReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespReachVCA" xs q) :
    (q = 47 ∧ xs = [cls m46.term, cls m47.term, cls m48.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(47, [m46.term, m47.term, m48.term])] at hr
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
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_SingleRootCert : Models sourceTheory.sig (actionsTrace witness) spdm_kex.SingleRootCert.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "RootOnce" [] time_i) ∧ (observed "RootOnce" [] time_j)) → (time_i = time_j))))
  intro time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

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

theorem proof : spdm_kex.can_reach_VCA_resp := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m46.term, m46.built, m47.term, m47.built, m48.term, m48.built, 47,
    ⟨47, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩⟩

#tamarin_check_axioms proof

end spdm_kex.can_reach_VCA_resp

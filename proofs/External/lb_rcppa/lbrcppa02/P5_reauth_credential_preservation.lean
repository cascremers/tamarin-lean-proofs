import External.lb_rcppa.lbrcppa02.Flow
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace LB_RCPPA.P5_reauth_credential_preservation
open Tamarin.Semantics GroundExecution
open LB_RCPPA

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := LB_RCPPA.deep

private def m0 : Value sourceTheory.sig := .fresh 1
private def m1 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m2 : Value sourceTheory.sig := .fresh 0
private def m3 : Value sourceTheory.sig := .app "pk" [m2] (by decide)
private def m4 : Value sourceTheory.sig := .fresh 5
private def m5 : Value sourceTheory.sig := .fresh 4
private def m6 : Value sourceTheory.sig := .fresh 6
private def m7 : Value sourceTheory.sig := .fresh 7
private def m8 : Value sourceTheory.sig := .app "pair" [m5, m7] (by decide)
private def m9 : Value sourceTheory.sig := .app "pair" [m6, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "h" [m9] (by decide)
private def m11 : Value sourceTheory.sig := .fresh 8
private def m12 : Value sourceTheory.sig := .app "mul" [m3, m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m10, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "h" [m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "generate_partial_key" [m14] (by decide)
private def m16 : Value sourceTheory.sig := .fresh 3
private def m17 : Value sourceTheory.sig := .fresh 2
private def m18 : Value sourceTheory.sig := .fresh 11
private def m19 : Value sourceTheory.sig := .pub "OldAuthority"
private def m20 : Value sourceTheory.sig := .pub "NewAuthority"

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.pairing (by decide +kernel) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    fresh sourceTheory 1,
    -- Setup_RTA
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("msk_ke", 1), ("msk_sig", 0)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    fresh sourceTheory 2,
    fresh sourceTheory 3,
    -- Setup_RTA
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("msk_ke", 3), ("msk_sig", 2)],
      publicNames := [("RTA", "NewAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    fresh sourceTheory 4,
    fresh sourceTheory 5,
    -- Vehicle_Init_Register
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
      fresh := [("req_id", 5), ("vid", 4)],
      messages := [("mpk_ke", m1), ("mpk_sig", m3)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    fresh sourceTheory 6,
    fresh sourceTheory 7,
    -- RTA_Process_Registration
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
      fresh := [("kk", 6), ("vp", 7)],
      messages := [("mpk_ke", m1), ("mpk_sig", m3), ("msk_ke", m0), ("msk_sig", m2), ("req_id", m4), ("vid", m5)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    fresh sourceTheory 8,
    -- Vehicle_Setup_Signature_Key
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("rand", 8)],
      messages := [("kk", m6), ("mpk_ke", m1), ("mpk_sig", m3), ("ppid", m10), ("vid", m5)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    -- RTA_Generate_Partial_Key
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
      messages := [("msk_ke", m0), ("msk_sig", m2), ("ppid", m10), ("pv1", m12), ("vid", m5)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    fresh sourceTheory 9,
    fresh sourceTheory 10,
    -- Vehicle_Setup_Complete
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
      fresh := [("rand2", 9), ("rand3", 10)],
      messages := [("cv", m11), ("dv", m15), ("kk", m6), ("mpk_ke", m1), ("mpk_sig", m3), ("ppid", m10), ("pv1", m12), ("vid", m5)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    fresh sourceTheory 11,
    -- Vehicle_Reauth_Request
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
      fresh := [("rid", 11)],
      messages := [("kk", m6), ("msk_ke", m16), ("msk_sig", m17), ("ppid", m10), ("vid", m5), ("vp", m7)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    -- RTA_Forward_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
      messages := [("msk_ke", m16), ("msk_sig", m17), ("req_id", m18), ("vid", m5)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    -- RTA_Check_ML_Found
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      messages := [("kk", m6), ("ppid", m10), ("req_id", m18), ("vid", m5), ("vp", m7)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    -- RTA_Process_Found
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
      messages := [("kk", m6), ("ppid", m10), ("req_id", m18), ("vid", m5), ("vp", m7)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] },
    -- Vehicle_Reauth_Complete
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
      messages := [("kk", m6), ("ppid", m10), ("req_id", m18), ("vid", m5), ("vp", m7)],
      publicNames := [("RTA", "OldAuthority"), ("RTA_check", "OldAuthority"), ("RTA_new", "NewAuthority"), ("RTA_old", "OldAuthority")] } ]

private theorem distinctFreeMessages (a b : Message)
    (ha : TamarinDyLean.freeMessage sourceTheory.sig a = true)
    (hb : TamarinDyLean.freeMessage sourceTheory.sig b = true) (different : a ≠ b) :
    Msg.cls sourceTheory.sig.equations a ≠ Msg.cls sourceTheory.sig.equations b :=
  fun eq => different (TamarinDyLean.freeMessage_injective Flow.signatureOK rfl ha hb eq)

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_HasAuthKey {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HasAuthKey" xs q) :
    (q = 18 ∧ xs = [cls m10.term, cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m10.term, m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReauthComplete {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReauthComplete" xs q) :
    (q = 24 ∧ xs = [cls m5.term, cls m10.term, cls m19.term, cls m20.term, cls m18.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m5.term, m10.term, m19.term, m20.term, m18.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReauthRequest {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReauthRequest" xs q) :
    (q = 20 ∧ xs = [cls m5.term, cls m10.term, cls m19.term, cls m20.term, cls m18.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m5.term, m10.term, m19.term, m20.term, m18.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RegisterVehicle {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RegisterVehicle" xs q) :
    (q = 12 ∧ xs = [cls m19.term, cls m5.term, cls m10.term, cls m7.term, cls m6.term, cls m4.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(12, [m19.term, m5.term, m10.term, m7.term, m6.term, m4.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SetupComplete {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SetupComplete" xs q) :
    (q = 18 ∧ xs = [cls m19.term, cls m5.term, cls m10.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m19.term, m5.term, m10.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SetupRTA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SetupRTA" xs q) :
    (q = 3 ∧ xs = [cls m19.term]) ∨
    (q = 6 ∧ xs = [cls m20.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(3, [m19.term]), (6, [m20.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_TransferML {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TransferML" xs q) :
    (q = 23 ∧ xs = [cls m19.term, cls m20.term, cls m5.term, cls m18.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(23, [m19.term, m20.term, m5.term, m18.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TransferVehicle {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TransferVehicle" xs q) :
    (q = 23 ∧ xs = [cls m20.term, cls m5.term, cls m10.term, cls m7.term, cls m6.term, cls m18.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(23, [m20.term, m5.term, m10.term, m7.term, m6.term, m18.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem ground_RegisterVehicle : observed "RegisterVehicle" [cls m19.term, cls m5.term, cls m10.term, cls m7.term, cls m6.term, cls m4.term] 12 :=
  hasAction_sound (i := 11) (rep := rep) («as» := witness) (name := "RegisterVehicle")
    (args := [m19.term, m5.term, m10.term, m7.term, m6.term, m4.term]) (by decide +kernel)

private theorem ground_TransferML : observed "TransferML" [cls m19.term, cls m20.term, cls m5.term, cls m18.term] 23 :=
  hasAction_sound (i := 22) (rep := rep) («as» := witness) (name := "TransferML")
    (args := [m19.term, m20.term, m5.term, m18.term]) (by decide +kernel)

private theorem ground_ReauthComplete : observed "ReauthComplete" [cls m5.term, cls m10.term, cls m19.term, cls m20.term, cls m18.term] 24 :=
  hasAction_sound (i := 23) (rep := rep) («as» := witness) (name := "ReauthComplete")
    (args := [m5.term, m10.term, m19.term, m20.term, m18.term]) (by decide +kernel)

private theorem law_unique_rta_setup : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.unique_rta_setup.deep := by
  intro θ _
  change (∀ (msg_rta : Message), InDomain sourceTheory.sig .msg msg_rta → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "SetupRTA" [cls msg_rta] time_i) ∧ (observed "SetupRTA" [cls msg_rta] time_j)) → (time_i = time_j)))))
  intro msg_rta _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_SetupRTA h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_SetupRTA h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m20.term ≠ cls m19.term :=
    distinctFreeMessages m20.term m19.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_ppidexpired_when_valid : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.ppidexpired_when_valid.deep := by
  intro θ _
  change (∀ (msg_rta : Message), InDomain sourceTheory.sig .msg msg_rta → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp → (∀ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk → (∀ (time_i : Rat), ((observed "PPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_i) → (((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "RegisterVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))) ∨ ((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "TransferVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))) ∨ ((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "ReregisterVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))) ∨ (∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (time_j : Rat), ((observed "MLAdd" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk] time_j) ∧ (time_j < time_i))))))) ∧ ((¬ (∃ (time_k : Rat), ((observed "PPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))) ∨ ((¬ (∃ (time_k : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))) ∨ (¬ (∃ (time_k : Rat), ((observed "MLExpire" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))))))))))
  intro msg_rta _ msg_ppid _ msg_vp _ msg_kk _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_vp_expiration_setup : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.vp_expiration_setup.deep := by
  intro θ _
  change (∀ (msg_rta : Message), InDomain sourceTheory.sig .msg msg_rta → (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp → (∀ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk → (∀ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "RegisterVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_i) ∧ ((observed "SetupComplete" [cls msg_rta, cls msg_vid, cls msg_ppid] time_j) ∧ (observed "PPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k))) → ((time_i < time_j) ∧ (time_j < time_k))))))))))))
  intro msg_rta _ msg_vid _ msg_ppid _ msg_vp _ msg_kk _ msg_req_id _ time_i time_j time_k
  rintro ⟨h0, ⟨h1, h2⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h2).elim

private theorem law_vp_expiration_reauth : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.vp_expiration_reauth.deep := by
  intro θ _
  change (∀ (msg_rta_new : Message), InDomain sourceTheory.sig .msg msg_rta_new → (∀ (msg_rta_old : Message), InDomain sourceTheory.sig .msg msg_rta_old → (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp → (∀ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk → (∀ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "SetupComplete" [cls msg_rta_old, cls msg_vid, cls msg_ppid] time_i) ∧ ((observed "TransferVehicle" [cls msg_rta_new, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (observed "PPIDExpired" [cls msg_rta_new, cls msg_ppid, cls msg_vp, cls msg_kk] time_k))) → ((time_i < time_j) ∧ (time_j < time_k)))))))))))))
  intro msg_rta_new _ msg_rta_old _ msg_vid _ msg_ppid _ msg_vp _ msg_kk _ msg_req_id _ time_i time_j time_k
  rintro ⟨h0, ⟨h1, h2⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h2).elim

private theorem law_vp_expiration_reregister : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.vp_expiration_reregister.deep := by
  intro θ _
  change (∀ (msg_rta : Message), InDomain sourceTheory.sig .msg msg_rta → (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp → (∀ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk → (∀ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "ReregisterVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_i) ∧ ((observed "ReauthSignatureKey" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_req_id] time_j) ∧ (observed "PPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k))) → ((time_i < time_j) ∧ (time_j < time_k))))))))))))
  intro msg_rta _ msg_vid _ msg_ppid _ msg_vp _ msg_kk _ msg_req_id _ time_i time_j time_k
  rintro ⟨h0, ⟨h1, h2⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_share_init_valid_ppid : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.share_init_valid_ppid.deep := by
  intro θ _
  change (∀ (msg_rta : Message), InDomain sourceTheory.sig .msg msg_rta → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rsu_id : Message), InDomain sourceTheory.sig .msg msg_rsu_id → (∀ (time_i : Rat), ((observed "ShareInit" [cls msg_rta, cls msg_ppid, cls msg_rsu_id] time_i) → (((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "RegisterVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))))) ∨ ((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "TransferVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))))) ∨ ((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "ReregisterVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))))) ∨ (∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_j : Rat), ((observed "MLAdd" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk] time_j) ∧ (time_j < time_i))))))))) ∧ ((¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "PPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))) ∨ ((¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))) ∨ (¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "MLExpire" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i))))))))))))))
  intro msg_rta _ msg_ppid _ msg_rsu_id _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_equality_check : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.equality_check.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_session_key_generation : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.session_key_generation.deep := by
  intro θ _
  change (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rsu_id : Message), InDomain sourceTheory.sig .msg msg_rsu_id → (∀ (msg_ki1 : Message), InDomain sourceTheory.sig .msg msg_ki1 → (∀ (msg_ki2 : Message), InDomain sourceTheory.sig .msg msg_ki2 → (∀ (msg_dp : Message), InDomain sourceTheory.sig .msg msg_dp → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "CreateSession" [cls msg_ppid, cls msg_rsu_id, cls msg_ki1, cls msg_dp] time_i) ∧ (observed "CreateSession" [cls msg_ppid, cls msg_rsu_id, cls msg_ki2, cls msg_dp] time_j)) → ((EqE sourceTheory.sig.equations msg_ki1 msg_ki2) ∧ (time_i = time_j))))))))))
  intro msg_ppid _ msg_rsu_id _ msg_ki1 _ msg_ki2 _ msg_dp _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_session_period_binding : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.session_period_binding.deep := by
  intro θ _
  change (∀ (msg_kr : Message), InDomain sourceTheory.sig .msg msg_kr → (∀ (msg_dp1 : Message), InDomain sourceTheory.sig .msg msg_dp1 → (∀ (msg_dp2 : Message), InDomain sourceTheory.sig .msg msg_dp2 → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rsu_id : Message), InDomain sourceTheory.sig .msg msg_rsu_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), (∀ (time_l : Rat), (((observed "AuthPeriod" [cls msg_kr, cls msg_dp1] time_i) ∧ ((observed "AuthPeriod" [cls msg_kr, cls msg_dp2] time_j) ∧ ((observed "CreateSession" [cls msg_ppid, cls msg_rsu_id, cls msg_kr, cls msg_dp1] time_k) ∧ (observed "CreateSession" [cls msg_ppid, cls msg_rsu_id, cls msg_kr, cls msg_dp2] time_l)))) → ((EqE sourceTheory.sig.equations msg_dp1 msg_dp2) ∧ ((time_i = time_j) ∧ (time_k = time_l)))))))))))))
  intro msg_kr _ msg_dp1 _ msg_dp2 _ msg_ppid _ msg_rsu_id _ time_i time_j time_k time_l
  rintro ⟨h0, ⟨h1, ⟨h2, h3⟩⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_valid_session_when_used : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.valid_session_when_used.deep := by
  intro θ _
  change (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rsu_id : Message), InDomain sourceTheory.sig .msg msg_rsu_id → (∀ (msg_ki : Message), InDomain sourceTheory.sig .msg msg_ki → (∀ (msg_dp : Message), InDomain sourceTheory.sig .msg msg_dp → (∀ (time_i : Rat), ((observed "UseSession" [cls msg_ppid, cls msg_rsu_id, cls msg_ki, cls msg_dp] time_i) → (∃ (time_j : Rat), ((observed "CreateSession" [cls msg_ppid, cls msg_rsu_id, cls msg_ki, cls msg_dp] time_j) ∧ ((time_j < time_i) ∧ (¬ (∃ (time_k : Rat), ((observed "ExpireSession" [cls msg_ppid, cls msg_rsu_id, cls msg_ki, cls msg_dp] time_k) ∧ (time_k < time_i)))))))))))))
  intro msg_ppid _ msg_rsu_id _ msg_ki _ msg_dp _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_protocol_flow_and_key_agreement : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.protocol_flow_and_key_agreement.deep := by
  intro θ _
  change (∀ (msg_rta : Message), InDomain sourceTheory.sig .msg msg_rta → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rsu_id : Message), InDomain sourceTheory.sig .msg msg_rsu_id → (∀ (msg_ki : Message), InDomain sourceTheory.sig .msg msg_ki → (∀ (msg_kr : Message), InDomain sourceTheory.sig .msg msg_kr → (∀ (time_i1 : Rat), (∀ (time_i2 : Rat), (∀ (time_i3 : Rat), (∀ (time_i4 : Rat), (((observed "ShareInit" [cls msg_rta, cls msg_ppid, cls msg_rsu_id] time_i1) ∧ ((observed "RSUResponse" [cls msg_ppid, cls msg_rsu_id] time_i2) ∧ ((observed "VehicleKeyGen" [cls msg_ppid, cls msg_rsu_id, cls msg_ki] time_i3) ∧ ((observed "RSUKeyGen" [cls msg_ppid, cls msg_rsu_id, cls msg_kr] time_i4) ∧ ((time_i1 < time_i2) ∧ ((time_i2 < time_i3) ∧ (time_i3 < time_i4))))))) → (EqE sourceTheory.sig.equations msg_ki msg_kr)))))))))))
  intro msg_rta _ msg_ppid _ msg_rsu_id _ msg_ki _ msg_kr _ time_i1 time_i2 time_i3 time_i4
  rintro ⟨h0, ⟨h1, ⟨h2, ⟨h3, ⟨h4, ⟨h5, h6⟩⟩⟩⟩⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_ring_init_valid_signer : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.ring_init_valid_signer.deep := by
  intro θ _
  change (∀ (msg_rta : Message), InDomain sourceTheory.sig .msg msg_rta → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (time_i : Rat), ((observed "RingInit" [cls msg_rta, cls msg_ppid] time_i) → (((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "RegisterVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))))) ∨ ((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "TransferVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))))) ∨ ((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "ReregisterVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))))) ∨ (∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_j : Rat), ((observed "MLAdd" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk] time_j) ∧ (time_j < time_i))))))))) ∧ ((¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "PPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))) ∨ ((¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))) ∨ (¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "MLExpire" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))))))))))
  intro msg_rta _ msg_ppid _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_ring_members_distinct : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.ring_members_distinct.deep := by
  intro θ _
  change (∀ (msg_p1 : Message), InDomain sourceTheory.sig .msg msg_p1 → (∀ (msg_p2 : Message), InDomain sourceTheory.sig .msg msg_p2 → (∀ (msg_p3 : Message), InDomain sourceTheory.sig .msg msg_p3 → (∀ (msg_p4 : Message), InDomain sourceTheory.sig .msg msg_p4 → (∀ (msg_p5 : Message), InDomain sourceTheory.sig .msg msg_p5 → (∀ (time_i : Rat), ((observed "AllDistinct" [cls msg_p1, cls msg_p2, cls msg_p3, cls msg_p4, cls msg_p5] time_i) → ((¬ (EqE sourceTheory.sig.equations msg_p1 msg_p2)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_p1 msg_p3)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_p1 msg_p4)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_p1 msg_p5)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_p2 msg_p3)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_p2 msg_p4)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_p2 msg_p5)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_p3 msg_p4)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_p3 msg_p5)) ∧ (¬ (EqE sourceTheory.sig.equations msg_p4 msg_p5))))))))))))))))))
  intro msg_p1 _ msg_p2 _ msg_p3 _ msg_p4 _ msg_p5 _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_valid_ts_when_used : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.valid_ts_when_used.deep := by
  intro θ _
  change (∀ (msg_ts : Message), InDomain sourceTheory.sig .msg msg_ts → (∀ (time_i : Rat), ((observed "UseTS" [cls msg_ts] time_i) → (∃ (time_j : Rat), ((observed "CreateTS" [cls msg_ts] time_j) ∧ ((time_j < time_i) ∧ (¬ (∃ (time_k : Rat), ((observed "ExpireTS" [cls msg_ts] time_k) ∧ (time_k < time_i))))))))))
  intro msg_ts _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_no_message_replay : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.no_message_replay.deep := by
  intro θ _
  change (∀ (msg_ppid_r : Message), InDomain sourceTheory.sig .msg msg_ppid_r → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_msg : Message), InDomain sourceTheory.sig .msg msg_msg → (∀ (msg_sig : Message), InDomain sourceTheory.sig .msg msg_sig → (∀ (msg_ts : Message), InDomain sourceTheory.sig .msg msg_ts → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "VerifyTimestamp" [cls msg_ppid_r, cls msg_ppid, cls msg_msg, cls msg_sig, cls msg_ts] time_i) ∧ (observed "VerifyTimestamp" [cls msg_ppid_r, cls msg_ppid, cls msg_msg, cls msg_sig, cls msg_ts] time_j)) → (time_i = time_j)))))))))
  intro msg_ppid_r _ msg_ppid _ msg_msg _ msg_sig _ msg_ts _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_signature_verification : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.signature_verification.deep := by
  intro θ _
  change (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_msg : Message), InDomain sourceTheory.sig .msg msg_msg → (∀ (msg_Z : Message), InDomain sourceTheory.sig .msg msg_Z → (∀ (msg_Kv : Message), InDomain sourceTheory.sig .msg msg_Kv → (∀ (msg_mu : Message), InDomain sourceTheory.sig .msg msg_mu → (∀ (time_i : Rat), ((observed "VerifySignature" [cls msg_ppid, cls msg_msg, cls msg_Z, cls msg_Kv, cls msg_mu] time_i) → ((∃ (msg_ring : Message), InDomain sourceTheory.sig .msg msg_ring ∧ (∃ (time_j : Rat), ((observed "SignGen" [cls msg_ppid, cls msg_ring, cls msg_msg, cls msg_mu, cls msg_Z, cls msg_Kv] time_j) ∧ (time_j < time_i)))) ∧ ((∃ (msg_sv1 : Message), InDomain sourceTheory.sig .msg msg_sv1 ∧ (∃ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R ∧ (∃ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y ∧ (∃ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b ∧ (∃ (time_k : Rat), ((observed "ZConstruction" [cls msg_Z, cls msg_sv1, cls msg_mu, cls msg_R, cls msg_y, cls msg_b] time_k) ∧ ((∃ (msg_mpk_sig : Message), InDomain sourceTheory.sig .msg msg_mpk_sig ∧ (∃ (msg_sum_pv : Message), InDomain sourceTheory.sig .msg msg_sum_pv ∧ (∃ (time_l : Rat), ((observed "MuConstruction" [cls msg_mu, cls msg_mpk_sig, cls msg_sum_pv, cls msg_msg, cls msg_y] time_l) ∧ (time_l < time_i))))) ∧ (time_k < time_i)))))))) ∧ (∃ (msg_pv1 : Message), InDomain sourceTheory.sig .msg msg_pv1 ∧ (∃ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R ∧ (∃ (time_m : Rat), ((observed "KConstruction" [cls msg_Kv, cls msg_ppid, cls msg_pv1, cls msg_R] time_m) ∧ (time_m < time_i))))))))))))))
  intro msg_ppid _ msg_msg _ msg_Z _ msg_Kv _ msg_mu _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_binding_verification : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.binding_verification.deep := by
  intro θ _
  change (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_msg : Message), InDomain sourceTheory.sig .msg msg_msg → (∀ (msg_B : Message), InDomain sourceTheory.sig .msg msg_B → (∀ (msg_ts : Message), InDomain sourceTheory.sig .msg msg_ts → (∀ (time_i : Rat), ((observed "VerifyBinding" [cls msg_ppid, cls msg_msg, cls msg_B, cls msg_ts] time_i) → ((∃ (msg_dv : Message), InDomain sourceTheory.sig .msg msg_dv ∧ (∃ (time_j : Rat), ((observed "BConstruction" [cls msg_B, cls msg_dv, cls msg_ppid, cls msg_ts] time_j) ∧ (time_j < time_i)))) ∧ (∃ (msg_ring : Message), InDomain sourceTheory.sig .msg msg_ring ∧ (∃ (msg_sig : Message), InDomain sourceTheory.sig .msg msg_sig ∧ (∃ (time_k : Rat), ((observed "MessagePackage" [cls msg_msg, cls msg_ring, cls msg_sig, cls msg_ppid, cls msg_ts] time_k) ∧ (time_k < time_i))))))))))))
  intro msg_ppid _ msg_msg _ msg_B _ msg_ts _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_verify_after_session : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.verify_after_session.deep := by
  intro θ _
  change (∀ (msg_ppid_r : Message), InDomain sourceTheory.sig .msg msg_ppid_r → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_msg : Message), InDomain sourceTheory.sig .msg msg_msg → (∀ (msg_ts : Message), InDomain sourceTheory.sig .msg msg_ts → (∀ (msg_dp : Message), InDomain sourceTheory.sig .msg msg_dp → (∀ (msg_rsu_id : Message), InDomain sourceTheory.sig .msg msg_rsu_id → (∀ (msg_ki : Message), InDomain sourceTheory.sig .msg msg_ki → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "VerifyTimestamp" [cls msg_ppid_r, cls msg_ppid, cls msg_msg, cls msg_ts, cls msg_dp] time_i) ∧ (observed "ExpireSession" [cls msg_ppid_r, cls msg_rsu_id, cls msg_ki, cls msg_dp] time_j)) → (time_i < time_j)))))))))))
  intro msg_ppid_r _ msg_ppid _ msg_msg _ msg_ts _ msg_dp _ msg_rsu_id _ msg_ki _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_different_rtas_reauth : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.different_rtas_reauth.deep := by
  intro θ _
  change (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rta_old : Message), InDomain sourceTheory.sig .msg msg_rta_old → (∀ (msg_rta_new : Message), InDomain sourceTheory.sig .msg msg_rta_new → (∀ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id → (∀ (time_i : Rat), ((observed "ReauthRequest" [cls msg_vid, cls msg_ppid, cls msg_rta_old, cls msg_rta_new, cls msg_req_id] time_i) → (¬ (EqE sourceTheory.sig.equations msg_rta_old msg_rta_new)))))))))
  intro msg_vid _ msg_ppid _ msg_rta_old _ msg_rta_new _ msg_req_id _ time_i
  rintro h0
  rintro h1
  have rows_h0 := possibilities_ReauthRequest h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m20.term ≠ cls m19.term :=
    distinctFreeMessages m20.term m19.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_reauth_request_when_valid : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.reauth_request_when_valid.deep := by
  intro θ _
  change (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rta_old : Message), InDomain sourceTheory.sig .msg msg_rta_old → (∀ (msg_rta_new : Message), InDomain sourceTheory.sig .msg msg_rta_new → (∀ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id → (∀ (time_i : Rat), ((observed "ReauthRequest" [cls msg_vid, cls msg_ppid, cls msg_rta_old, cls msg_rta_new, cls msg_req_id] time_i) → (((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id_old : Message), InDomain sourceTheory.sig .msg msg_req_id_old ∧ (∃ (time_j : Rat), ((observed "RegisterVehicle" [cls msg_rta_old, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id_old] time_j) ∧ (time_j < time_i)))))) ∨ ((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id_old : Message), InDomain sourceTheory.sig .msg msg_req_id_old ∧ (∃ (time_j : Rat), ((observed "TransferVehicle" [cls msg_rta_old, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id_old] time_j) ∧ (time_j < time_i)))))) ∨ ((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id_old : Message), InDomain sourceTheory.sig .msg msg_req_id_old ∧ (∃ (time_j : Rat), ((observed "ReregisterVehicle" [cls msg_rta_old, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id_old] time_j) ∧ (time_j < time_i)))))) ∨ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_j : Rat), ((observed "MLAdd" [cls msg_rta_old, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk] time_j) ∧ (time_j < time_i)))))))) ∧ ((¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "PPIDExpired" [cls msg_rta_old, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))) ∨ ((¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta_old, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))) ∨ (¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "MLExpire" [cls msg_rta_old, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i))))))))))))))))
  intro msg_vid _ msg_ppid _ msg_rta_old _ msg_rta_new _ msg_req_id _ time_i
  rintro h0
  have rows_h0 := possibilities_ReauthRequest h0
  simp only [List.cons.injEq, and_true] at rows_h0
  try simp only [← Msg.cls_eq_iff] at *
  constructor
  · left
    refine ⟨m7.term,m7.built,m6.term,m6.built,m4.term,m4.built,12,?_,?_⟩
    · grind only [ground_RegisterVehicle]
    · grind only
  · left
    rintro ⟨v,_,k,_,t,seen,_⟩
    exact absent (steps := witness) (by rfl) seen

private theorem law_vehicle_reauth_after_complete : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.vehicle_reauth_after_complete.deep := by
  intro θ _
  change (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rta_old : Message), InDomain sourceTheory.sig .msg msg_rta_old → (∀ (msg_rta_cur : Message), InDomain sourceTheory.sig .msg msg_rta_cur → (∀ (msg_rta_new : Message), InDomain sourceTheory.sig .msg msg_rta_new → (∀ (msg_req_id1 : Message), InDomain sourceTheory.sig .msg msg_req_id1 → (∀ (msg_req_id2 : Message), InDomain sourceTheory.sig .msg msg_req_id2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "ReauthRequest" [cls msg_vid, cls msg_ppid, cls msg_rta_old, cls msg_rta_cur, cls msg_req_id1] time_i) ∧ ((observed "ReauthRequest" [cls msg_vid, cls msg_ppid, cls msg_rta_cur, cls msg_rta_new, cls msg_req_id2] time_j) ∧ (time_i < time_j))) → ((∃ (time_k : Rat), ((observed "ReauthComplete" [cls msg_vid, cls msg_ppid, cls msg_rta_old, cls msg_rta_cur, cls msg_req_id1] time_k) ∧ ((time_i < time_k) ∧ (time_k < time_j)))) ∨ (∃ (time_k : Rat), ((observed "SetupComplete" [cls msg_rta_cur, cls msg_vid, cls msg_ppid] time_k) ∧ ((time_i < time_k) ∧ (time_k < time_j)))))))))))))))
  intro msg_vid _ msg_ppid _ msg_rta_old _ msg_rta_cur _ msg_rta_new _ msg_req_id1 _ msg_req_id2 _ time_i time_j
  rintro ⟨h0, ⟨h1, h2⟩⟩
  have rows_h0 := possibilities_ReauthRequest h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_ReauthRequest h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m20.term ≠ cls m19.term :=
    distinctFreeMessages m20.term m19.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_reauth_state_consistency : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.reauth_state_consistency.deep := by
  intro θ _
  change (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rta_old : Message), InDomain sourceTheory.sig .msg msg_rta_old → (∀ (msg_rta_new : Message), InDomain sourceTheory.sig .msg msg_rta_new → (∀ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "ReauthRequest" [cls msg_vid, cls msg_ppid, cls msg_rta_old, cls msg_rta_new, cls msg_req_id] time_i) ∧ (observed "ReauthComplete" [cls msg_vid, cls msg_ppid, cls msg_rta_old, cls msg_rta_new, cls msg_req_id] time_j)) → (∃ (time_k : Rat), ((observed "TransferML" [cls msg_rta_old, cls msg_rta_new, cls msg_vid, cls msg_req_id] time_k) ∧ ((time_i < time_k) ∧ ((time_k < time_j) ∧ (¬ (∃ (msg_rta_other : Message), InDomain sourceTheory.sig .msg msg_rta_other ∧ (∃ (msg_req_id2 : Message), InDomain sourceTheory.sig .msg msg_req_id2 ∧ (∃ (time_l : Rat), ((observed "TransferML" [cls msg_rta_old, cls msg_rta_other, cls msg_vid, cls msg_req_id2] time_l) ∧ ((time_i < time_l) ∧ ((time_l < time_j) ∧ (¬ (EqE sourceTheory.sig.equations msg_rta_other msg_rta_new)))))))))))))))))))))
  intro msg_vid _ msg_ppid _ msg_rta_old _ msg_rta_new _ msg_req_id _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_ReauthRequest h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_ReauthComplete h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  refine ⟨23,?_,?_,?_,?_⟩
  · grind only [ground_TransferML]
  · grind only
  · grind only
  · rintro ⟨other,_,request,_,t,transfer,_,_,different⟩
    have facts := possibilities_TransferML transfer
    simp only [List.cons.injEq,and_true] at facts
    grind only

private theorem law_find_duplicate_ml : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.find_duplicate_ml.deep := by
  intro θ _
  change (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_rta_new : Message), InDomain sourceTheory.sig .msg msg_rta_new → (∀ (msg_ppid_new : Message), InDomain sourceTheory.sig .msg msg_ppid_new → (∀ (msg_rta_old : Message), InDomain sourceTheory.sig .msg msg_rta_old → (∀ (msg_ppid_old : Message), InDomain sourceTheory.sig .msg msg_ppid_old → (∀ (time_i : Rat), ((observed "DuplicateML" [cls msg_vid, cls msg_rta_new, cls msg_ppid_new, cls msg_rta_old, cls msg_ppid_old] time_i) → (¬ (((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "PPIDExpired" [cls msg_rta_new, cls msg_ppid_new, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i))))) ∨ ((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta_new, cls msg_ppid_new, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i))))) ∨ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "MLExpire" [cls msg_rta_new, cls msg_ppid_new, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i))))))) ∧ ((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_j : Rat), ((observed "PPIDExpired" [cls msg_rta_old, cls msg_ppid_old, cls msg_vp, cls msg_kk] time_j) ∧ (time_j < time_i))))) ∨ ((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_j : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta_old, cls msg_ppid_old, cls msg_vp, cls msg_kk] time_j) ∧ (time_j < time_i))))) ∨ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_j : Rat), ((observed "MLExpire" [cls msg_rta_old, cls msg_ppid_old, cls msg_vp, cls msg_kk] time_j) ∧ (time_j < time_i))))))))))))))))
  intro msg_vid _ msg_rta_new _ msg_ppid_new _ msg_rta_old _ msg_ppid_old _ time_i
  rintro h0
  rintro ⟨h1, h2⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_expire_older : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.expire_older.deep := by
  intro θ _
  change (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_rta_new : Message), InDomain sourceTheory.sig .msg msg_rta_new → (∀ (msg_ppid_new : Message), InDomain sourceTheory.sig .msg msg_ppid_new → (∀ (msg_rta_old : Message), InDomain sourceTheory.sig .msg msg_rta_old → (∀ (msg_ppid_old : Message), InDomain sourceTheory.sig .msg msg_ppid_old → (∀ (time_i : Rat), (((observed "DuplicateML" [cls msg_vid, cls msg_rta_new, cls msg_ppid_new, cls msg_rta_old, cls msg_ppid_old] time_i) ∧ (((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "RegisterVehicle" [cls msg_rta_new, cls msg_vid, cls msg_ppid_new, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i)))))) ∨ ((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "TransferVehicle" [cls msg_rta_new, cls msg_vid, cls msg_ppid_new, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i)))))) ∨ ((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "ReregisterVehicle" [cls msg_rta_new, cls msg_vid, cls msg_ppid_new, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i)))))) ∨ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_j : Rat), ((observed "MLAdd" [cls msg_rta_new, cls msg_vid, cls msg_ppid_new, cls msg_vp, cls msg_kk] time_j) ∧ (time_j < time_i)))))))) ∧ ((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_k : Rat), ((observed "RegisterVehicle" [cls msg_rta_old, cls msg_vid, cls msg_ppid_old, cls msg_vp, cls msg_kk, cls msg_req_id] time_k) ∧ (time_k < time_i)))))) ∨ ((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_k : Rat), ((observed "TransferVehicle" [cls msg_rta_old, cls msg_vid, cls msg_ppid_old, cls msg_vp, cls msg_kk, cls msg_req_id] time_k) ∧ (time_k < time_i)))))) ∨ ((∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_k : Rat), ((observed "ReregisterVehicle" [cls msg_rta_old, cls msg_vid, cls msg_ppid_old, cls msg_vp, cls msg_kk, cls msg_req_id] time_k) ∧ (time_k < time_i)))))) ∨ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "MLAdd" [cls msg_rta_old, cls msg_vid, cls msg_ppid_old, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))))))) → (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (observed "ReauthPPIDExpired" [cls msg_rta_old, cls msg_ppid_old, cls msg_vp, cls msg_kk] time_i))))))))))
  intro msg_vid _ msg_rta_new _ msg_ppid_new _ msg_rta_old _ msg_ppid_old _ time_i
  rintro ⟨h0, ⟨h1, h2⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_valid_ml_transfer : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.valid_ml_transfer.deep := by
  intro θ _
  change (∀ (msg_rta_check : Message), InDomain sourceTheory.sig .msg msg_rta_check → (∀ (msg_rta_new : Message), InDomain sourceTheory.sig .msg msg_rta_new → (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id → (∀ (time_i : Rat), ((observed "TransferML" [cls msg_rta_check, cls msg_rta_new, cls msg_vid, cls msg_req_id] time_i) → ((¬ (∃ (msg_rta_other : Message), InDomain sourceTheory.sig .msg msg_rta_other ∧ (∃ (msg_vp_other : Message), InDomain sourceTheory.sig .msg msg_vp_other ∧ (∃ (msg_ppid_other : Message), InDomain sourceTheory.sig .msg msg_ppid_other ∧ (∃ (msg_kk_other : Message), InDomain sourceTheory.sig .msg msg_kk_other ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((¬ (EqE sourceTheory.sig.equations msg_rta_other msg_rta_check)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_rta_other msg_rta_new)) ∧ ((observed "RegisterVehicle" [cls msg_rta_other, cls msg_vid, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other, cls msg_req_id] time_j) ∧ ((time_j < time_i) ∧ ((¬ (∃ (time_k : Rat), ((observed "PPIDExpired" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_k) ∧ (time_k < time_i)))) ∧ ((¬ (∃ (time_l : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_l) ∧ (time_l < time_i)))) ∧ (¬ (∃ (time_m : Rat), ((observed "MLExpire" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_m) ∧ (time_m < time_i))))))))))))))))) ∨ ((¬ (∃ (msg_rta_other : Message), InDomain sourceTheory.sig .msg msg_rta_other ∧ (∃ (msg_vp_other : Message), InDomain sourceTheory.sig .msg msg_vp_other ∧ (∃ (msg_ppid_other : Message), InDomain sourceTheory.sig .msg msg_ppid_other ∧ (∃ (msg_kk_other : Message), InDomain sourceTheory.sig .msg msg_kk_other ∧ (∃ (msg_req_id2 : Message), InDomain sourceTheory.sig .msg msg_req_id2 ∧ (∃ (time_j : Rat), ((¬ (EqE sourceTheory.sig.equations msg_rta_other msg_rta_check)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_rta_other msg_rta_new)) ∧ ((observed "TransferVehicle" [cls msg_rta_other, cls msg_vid, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other, cls msg_req_id2] time_j) ∧ ((time_j < time_i) ∧ ((¬ (∃ (time_k : Rat), ((observed "PPIDExpired" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_k) ∧ (time_k < time_i)))) ∧ ((¬ (∃ (time_l : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_l) ∧ (time_l < time_i)))) ∧ (¬ (∃ (time_m : Rat), ((observed "MLExpire" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_m) ∧ (time_m < time_i))))))))))))))))) ∨ ((¬ (∃ (msg_rta_other : Message), InDomain sourceTheory.sig .msg msg_rta_other ∧ (∃ (msg_vp_other : Message), InDomain sourceTheory.sig .msg msg_vp_other ∧ (∃ (msg_ppid_other : Message), InDomain sourceTheory.sig .msg msg_ppid_other ∧ (∃ (msg_kk_other : Message), InDomain sourceTheory.sig .msg msg_kk_other ∧ (∃ (msg_req_id2 : Message), InDomain sourceTheory.sig .msg msg_req_id2 ∧ (∃ (time_j : Rat), ((¬ (EqE sourceTheory.sig.equations msg_rta_other msg_rta_check)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_rta_other msg_rta_new)) ∧ ((observed "ReregisterVehicle" [cls msg_rta_other, cls msg_vid, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other, cls msg_req_id2] time_j) ∧ ((time_j < time_i) ∧ ((¬ (∃ (time_k : Rat), ((observed "PPIDExpired" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_k) ∧ (time_k < time_i)))) ∧ ((¬ (∃ (time_l : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_l) ∧ (time_l < time_i)))) ∧ (¬ (∃ (time_m : Rat), ((observed "MLExpire" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_m) ∧ (time_m < time_i))))))))))))))))) ∨ (¬ (∃ (msg_rta_other : Message), InDomain sourceTheory.sig .msg msg_rta_other ∧ (∃ (msg_vp_other : Message), InDomain sourceTheory.sig .msg msg_vp_other ∧ (∃ (msg_ppid_other : Message), InDomain sourceTheory.sig .msg msg_ppid_other ∧ (∃ (msg_kk_other : Message), InDomain sourceTheory.sig .msg msg_kk_other ∧ (∃ (time_j : Rat), ((¬ (EqE sourceTheory.sig.equations msg_rta_other msg_rta_check)) ∧ ((¬ (EqE sourceTheory.sig.equations msg_rta_other msg_rta_new)) ∧ ((observed "MLAdd" [cls msg_rta_other, cls msg_vid, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_j) ∧ ((time_j < time_i) ∧ ((¬ (∃ (time_k : Rat), ((observed "PPIDExpired" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_k) ∧ (time_k < time_i)))) ∧ ((¬ (∃ (time_l : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_l) ∧ (time_l < time_i)))) ∧ (¬ (∃ (time_m : Rat), ((observed "MLExpire" [cls msg_rta_other, cls msg_ppid_other, cls msg_vp_other, cls msg_kk_other] time_m) ∧ (time_m < time_i)))))))))))))))))))))))))
  intro msg_rta_check _ msg_rta_new _ msg_vid _ msg_req_id _ time_i
  rintro h0
  have rows_h0 := possibilities_TransferML h0
  simp only [List.cons.injEq, and_true] at rows_h0
  try simp only [← Msg.cls_eq_iff] at *
  right
  right
  left
  rintro ⟨other,_,v,_,p,_,k,_,id,_,t,_,_,reg,_⟩
  exact absent (steps := witness) (by rfl) reg

private theorem law_unique_update : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.unique_update.deep := by
  intro θ _
  change (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rta1 : Message), InDomain sourceTheory.sig .msg msg_rta1 → (∀ (msg_rta2 : Message), InDomain sourceTheory.sig .msg msg_rta2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UpdateInit" [cls msg_ppid, cls msg_rta1] time_i) ∧ (observed "UpdateInit" [cls msg_ppid, cls msg_rta2] time_j)) → (time_i < time_j)))))))
  intro msg_ppid _ msg_rta1 _ msg_rta2 _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_update_init_when_valid : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.update_init_when_valid.deep := by
  intro θ _
  change (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rta : Message), InDomain sourceTheory.sig .msg msg_rta → (∀ (time_i : Rat), ((observed "UpdateInit" [cls msg_ppid, cls msg_rta] time_i) → (((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "RegisterVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))))) ∨ ((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "TransferVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))))) ∨ ((∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (msg_req_id : Message), InDomain sourceTheory.sig .msg msg_req_id ∧ (∃ (time_j : Rat), ((observed "ReregisterVehicle" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk, cls msg_req_id] time_j) ∧ (time_j < time_i))))))) ∨ (∃ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid ∧ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_j : Rat), ((observed "MLAdd" [cls msg_rta, cls msg_vid, cls msg_ppid, cls msg_vp, cls msg_kk] time_j) ∧ (time_j < time_i))))))))) ∧ ((¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "PPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))) ∨ ((¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "ReauthPPIDExpired" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))) ∨ (¬ (∃ (msg_vp : Message), InDomain sourceTheory.sig .msg msg_vp ∧ (∃ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk ∧ (∃ (time_k : Rat), ((observed "MLExpire" [cls msg_rta, cls msg_ppid, cls msg_vp, cls msg_kk] time_k) ∧ (time_k < time_i)))))))))))))
  intro msg_ppid _ msg_rta _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_update_flow_and_key_agreement : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.update_flow_and_key_agreement.deep := by
  intro θ _
  change (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_rta : Message), InDomain sourceTheory.sig .msg msg_rta → (∀ (msg_ki : Message), InDomain sourceTheory.sig .msg msg_ki → (∀ (msg_kr : Message), InDomain sourceTheory.sig .msg msg_kr → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), (((observed "UpdateInit" [cls msg_ppid, cls msg_rta] time_i) ∧ ((observed "RTAKeyGen" [cls msg_ppid, cls msg_rta, cls msg_kr] time_j) ∧ ((observed "VehicleUpdateKeyGen" [cls msg_ppid, cls msg_rta, cls msg_ki] time_k) ∧ ((time_i < time_j) ∧ (time_j < time_k))))) → (EqE sourceTheory.sig.equations msg_ki msg_kr)))))))))
  intro msg_ppid _ msg_rta _ msg_ki _ msg_kr _ time_i time_j time_k
  rintro ⟨h0, ⟨h1, ⟨h2, ⟨h3, h4⟩⟩⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_v_auth_key_use_only_available : Models sourceTheory.sig (actionsTrace witness) LB_RCPPA.v_auth_key_use_only_available.deep := by
  intro θ _
  change (∀ (msg_vid : Message), InDomain sourceTheory.sig .msg msg_vid → (∀ (msg_ppid : Message), InDomain sourceTheory.sig .msg msg_ppid → (∀ (msg_kk : Message), InDomain sourceTheory.sig .msg msg_kk → (∀ (time_i : Rat), ((observed "UseAuthKey" [cls msg_vid, cls msg_ppid, cls msg_kk] time_i) → ((∃ (time_j : Rat), ((observed "HasAuthKey" [cls msg_ppid, cls msg_kk] time_j) ∧ (time_j < time_i))) ∧ (¬ (∃ (time_k : Rat), ((observed "ExpireAuthKey" [cls msg_vid, cls msg_ppid, cls msg_kk] time_k) ∧ (time_k < time_i))))))))))
  intro msg_vid _ msg_ppid _ msg_kk _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) («as» := witness) (by decide +kernel) (by decide +kernel) (fun eq => TamarinDyLean.fresh_cls_inj Flow.signatureOK eq), ?_⟩
  intro r hr
  change r ∈ [LB_RCPPA.unique_rta_setup.deep, LB_RCPPA.ppidexpired_when_valid.deep, LB_RCPPA.vp_expiration_setup.deep, LB_RCPPA.vp_expiration_reauth.deep, LB_RCPPA.vp_expiration_reregister.deep, LB_RCPPA.share_init_valid_ppid.deep, LB_RCPPA.equality_check.deep, LB_RCPPA.session_key_generation.deep, LB_RCPPA.session_period_binding.deep, LB_RCPPA.valid_session_when_used.deep, LB_RCPPA.protocol_flow_and_key_agreement.deep, LB_RCPPA.ring_init_valid_signer.deep, LB_RCPPA.ring_members_distinct.deep, LB_RCPPA.valid_ts_when_used.deep, LB_RCPPA.no_message_replay.deep, LB_RCPPA.signature_verification.deep, LB_RCPPA.binding_verification.deep, LB_RCPPA.verify_after_session.deep, LB_RCPPA.different_rtas_reauth.deep, LB_RCPPA.reauth_request_when_valid.deep, LB_RCPPA.vehicle_reauth_after_complete.deep, LB_RCPPA.reauth_state_consistency.deep, LB_RCPPA.find_duplicate_ml.deep, LB_RCPPA.expire_older.deep, LB_RCPPA.valid_ml_transfer.deep, LB_RCPPA.unique_update.deep, LB_RCPPA.update_init_when_valid.deep, LB_RCPPA.update_flow_and_key_agreement.deep, LB_RCPPA.v_auth_key_use_only_available.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_unique_rta_setup
  · exact law_ppidexpired_when_valid
  · exact law_vp_expiration_setup
  · exact law_vp_expiration_reauth
  · exact law_vp_expiration_reregister
  · exact law_share_init_valid_ppid
  · exact law_equality_check
  · exact law_session_key_generation
  · exact law_session_period_binding
  · exact law_valid_session_when_used
  · exact law_protocol_flow_and_key_agreement
  · exact law_ring_init_valid_signer
  · exact law_ring_members_distinct
  · exact law_valid_ts_when_used
  · exact law_no_message_replay
  · exact law_signature_verification
  · exact law_binding_verification
  · exact law_verify_after_session
  · exact law_different_rtas_reauth
  · exact law_reauth_request_when_valid
  · exact law_vehicle_reauth_after_complete
  · exact law_reauth_state_consistency
  · exact law_find_duplicate_ml
  · exact law_expire_older
  · exact law_valid_ml_transfer
  · exact law_unique_update
  · exact law_update_init_when_valid
  · exact law_update_flow_and_key_agreement
  · exact law_v_auth_key_use_only_available

/-- The modeled transfer installs the vehicle and updates the list in the
same transition. The query requires a later credential installation. -/
theorem refutation : ¬ LB_RCPPA.P5_reauth_credential_preservation := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have alleged := claim (actionsTrace witness) admissible θ b.sorted
    m5.term m5.built m10.term m10.built m19.term m19.built m20.term m20.built m18.term m18.built 24 ground_ReauthComplete
  obtain ⟨k,transfer,_,later⟩ := alleged
  have first := (possibilities_TransferML transfer).1
  rcases later with h | h | h
  · obtain ⟨vp,_,kk,_,l,vehicle,strict,_⟩ := h
    have second := (possibilities_TransferVehicle vehicle).1
    change k = 23 at first
    change l = 23 at second
    change k < l at strict
    rw [first,second] at strict
    exact (by decide : ¬ (23 : Rat) < 23) strict
  · obtain ⟨vp,_,kk,_,l,reg,_⟩ := h
    exact absent (steps := witness) (by rfl) reg
  · obtain ⟨vp,_,kk,_,l,add,_⟩ := h
    exact absent (steps := witness) (by rfl) add

#tamarin_check_axioms refutation
end LB_RCPPA.P5_reauth_credential_preservation

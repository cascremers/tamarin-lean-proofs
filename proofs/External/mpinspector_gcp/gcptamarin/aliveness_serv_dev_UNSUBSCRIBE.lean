import TamarinDyLean.ProtocolProofs.GroundSingle
import External.mpinspector_gcp.gcptamarin.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace GCPIOT.aliveness_serv_dev_UNSUBSCRIBE
open Tamarin.Semantics GroundExecution
open GCPIOT

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := GCPIOT.deep

private def m0 : Value sourceTheory.sig := .fresh 6
private def m1 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m2 : Value sourceTheory.sig := .pub "$projectId"
private def m3 : Value sourceTheory.sig := .pub "$region"
private def m4 : Value sourceTheory.sig := .pub "$registryId"
private def m5 : Value sourceTheory.sig := .fresh 7
private def m6 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .app "pair" [m3, m6] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m2, m7] (by decide)
private def m9 : Value sourceTheory.sig := .pub "unused"
private def m10 : Value sourceTheory.sig := .pub "time"
private def m11 : Value sourceTheory.sig := .app "pair" [m10, m2] (by decide)
private def m12 : Value sourceTheory.sig := .fresh 8
private def m13 : Value sourceTheory.sig := .app "jwt" [m11, m0, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m9, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m8, m14] (by decide)
private def m16 : Value sourceTheory.sig := .fresh 19
private def m17 : Value sourceTheory.sig := .app "senc" [m15, m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "?t"
private def m19 : Value sourceTheory.sig := .app "pair" [m5, m18] (by decide)
private def m20 : Value sourceTheory.sig := .fresh 14
private def m21 : Value sourceTheory.sig := .app "senc" [m15, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "?qos"
private def m23 : Value sourceTheory.sig := .app "pair" [m18, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m5, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "senc" [m24, m20] (by decide)
private def m26 : Value sourceTheory.sig := .pub "$Server"
private def m27 : Value sourceTheory.sig := .pub "serv"
private def m28 : Value sourceTheory.sig := .pub "dev"
private def m29 : Value sourceTheory.sig := .pub "devId"
private def m30 : Value sourceTheory.sig := .app "pair" [m29, m5] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m28, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m27, m31] (by decide)
private def m33 : Value sourceTheory.sig := .pub "keyFmt"
private def m34 : Value sourceTheory.sig := .app "jwt_fmt" [m13] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m33, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m28, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m27, m36] (by decide)
private def m38 : Value sourceTheory.sig := .pub "projectId"
private def m39 : Value sourceTheory.sig := .app "pair" [m38, m2] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m28, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m27, m40] (by decide)
private def m42 : Value sourceTheory.sig := .pub "subTopic"
private def m43 : Value sourceTheory.sig := .app "pair" [m42, m18] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m28, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m27, m44] (by decide)
private def m46 : Value sourceTheory.sig := .pub "unsubTopic"
private def m47 : Value sourceTheory.sig := .app "pair" [m46, m18] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m28, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m27, m48] (by decide)
private def m50 : Value sourceTheory.sig := .pub "con"
private def m51 : Value sourceTheory.sig := .pub "sub"
private def m52 : Value sourceTheory.sig := .pub "unsub"
private def m53 : Value sourceTheory.sig := .app "jwt_verify" [m13, m11, m1] (by decide)
private def m54 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m28, m5] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m27, m26] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ -- init_server
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("Server", "$Server")] },
    -- init_server
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("Server", "$Server")] },
    fresh sourceTheory 6,
    fresh sourceTheory 7,
    fresh sourceTheory 8,
    -- init_dev
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("deviceId", 7), ("keyFmt", 8), ("skDev", 6)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    -- register_dev_in_serv
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("deviceId", 7)],
        messages := [("pkDev", m1)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    fresh sourceTheory 14,
    -- magical_process_of_key_negotiation
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("keyFmt", 8), ("skDev", 6)],
        messages := [("pkDevInServer", m1)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    fresh sourceTheory 19,
    -- magical_process_of_key_negotiation
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("deviceId", 7), ("key", 19), ("keyFmt", 8), ("skDev", 6)],
        messages := [("pkDevInServer", m1)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    -- reveal_tls_key
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("deviceId", 7), ("key", 19)],
        publicNames := [("Server", "$Server")] },
    -- reveal_tls_key
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("deviceId", 7), ("key", 14)],
        publicNames := [("Server", "$Server")] },
    fresh sourceTheory 28,
    -- dev_send_connect
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("deviceId", 7), ("key", 19), ("keyFmt", 8), ("session", 28), ("skDev", 6)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    observe sourceTheory m17,
    observe sourceTheory m16,
    construct sourceTheory "sdec" [m17, m16] (by decide +kernel),
    construct sourceTheory "fst" [m15] (by decide +kernel),
    construct sourceTheory "snd" [m8] (by decide +kernel),
    construct sourceTheory "snd" [m7] (by decide +kernel),
    construct sourceTheory "snd" [m6] (by decide +kernel),
    publicName sourceTheory "?t",
    construct sourceTheory "pair" [m5, m18] (by decide +kernel),
    send sourceTheory m19,
    observe sourceTheory m20,
    construct sourceTheory "senc" [m15, m20] (by decide +kernel),
    send sourceTheory m21,
    fresh sourceTheory 36,
    -- serv_send_connack
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("session", 36)],
        messages := [("password", m13), ("pkDev", m1)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    publicName sourceTheory "?qos",
    construct sourceTheory "pair" [m18, m22] (by decide +kernel),
    construct sourceTheory "pair" [m5, m23] (by decide +kernel),
    construct sourceTheory "senc" [m24, m20] (by decide +kernel),
    send sourceTheory m25,
    fresh sourceTheory 42,
    -- serv_send_suback
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("serverQos", 42), ("session", 36)],
        messages := [("pkDev", m1), ("qos", m22), ("topic", m18)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    -- serv_send_unsuback
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("serverQos", 42), ("session", 36)],
        messages := [("pkDev", m1), ("topic", m18)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Commit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit" xs q) :
    (q = 30 ∧ xs = [cls m26.term, cls m5.term, cls m32.term]) ∨
    (q = 30 ∧ xs = [cls m26.term, cls m5.term, cls m37.term]) ∨
    (q = 30 ∧ xs = [cls m26.term, cls m5.term, cls m41.term]) ∨
    (q = 37 ∧ xs = [cls m26.term, cls m5.term, cls m45.term]) ∨
    (q = 38 ∧ xs = [cls m26.term, cls m5.term, cls m49.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(30, [m26.term, m5.term, m32.term]), (30, [m26.term, m5.term, m37.term]), (30, [m26.term, m5.term, m41.term]), (37, [m26.term, m5.term, m45.term]), (38, [m26.term, m5.term, m49.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_Create {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Create" xs q) :
    (q = 15 ∧ xs = [cls m50.term, cls m28.term, cls m5.term]) ∨
    (q = 30 ∧ xs = [cls m50.term, cls m27.term, cls m26.term]) ∨
    (q = 37 ∧ xs = [cls m51.term, cls m27.term, cls m26.term]) ∨
    (q = 38 ∧ xs = [cls m52.term, cls m27.term, cls m26.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(15, [m50.term, m28.term, m5.term]), (30, [m50.term, m27.term, m26.term]), (37, [m51.term, m27.term, m26.term]), (38, [m52.term, m27.term, m26.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 30 ∧ xs = [cls m53.term, cls m54.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(30, [m53.term, m54.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Honest {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Honest" xs q) :
    (q = 15 ∧ xs = [cls m55.term]) ∨
    (q = 15 ∧ xs = [cls m56.term]) ∨
    (q = 30 ∧ xs = [cls m55.term]) ∨
    (q = 30 ∧ xs = [cls m56.term]) ∨
    (q = 37 ∧ xs = [cls m55.term]) ∨
    (q = 37 ∧ xs = [cls m56.term]) ∨
    (q = 38 ∧ xs = [cls m55.term]) ∨
    (q = 38 ∧ xs = [cls m56.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(15, [m55.term]), (15, [m56.term]), (30, [m55.term]), (30, [m56.term]), (37, [m55.term]), (37, [m56.term]), (38, [m55.term]), (38, [m56.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))

private theorem rowsA_Create {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Create" [a0, a1, a2] q) :
    (q = 15 ∧ a0 = cls m50.term ∧ a1 = cls m28.term ∧ a2 = cls m5.term) ∨
    (q = 30 ∧ a0 = cls m50.term ∧ a1 = cls m27.term ∧ a2 = cls m26.term) ∨
    (q = 37 ∧ a0 = cls m51.term ∧ a1 = cls m27.term ∧ a2 = cls m26.term) ∨
    (q = 38 ∧ a0 = cls m52.term ∧ a1 = cls m27.term ∧ a2 = cls m26.term) := by
  rcases possibilities_Create h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inl ⟨hq, e0, e1, e2⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (⟨hq, e0, e1, e2⟩)))

private theorem rowsA_Eq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Eq" [a0, a1] q) :
    (q = 30 ∧ a0 = cls m53.term ∧ a1 = cls m54.term) := by
  rcases possibilities_Eq h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) GCPIOT.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x_0 _ x_1 _ t_2
  rintro h_3
  rcases rowsA_Eq h_3 with ⟨rfl, e_4, e_5⟩
  exact Msg.cls_eq_iff.mp ((e_4.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m53.term = rep.repr m54.term)).trans (rep.sound _)))).trans e_5.symm)

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) GCPIOT.Inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_x] time_i) → False)))
  intro x_6 _ t_7
  rintro h_8
  exact (absent (steps := witness) (f := _) (by rfl) h_8).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [GCPIOT.Equality.deep, GCPIOT.Inequality.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact law_Equality
  · exact law_Inequality

theorem refutation : ¬ GCPIOT.aliveness_serv_dev_UNSUBSCRIBE := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b → (∀ (msg_t : Message), InDomain sourceTheory.sig .msg msg_t → (∀ (time_i : Rat), ((observed "Commit" [cls msg_a, cls msg_b, cls (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "unsubTopic".toUTF8), msg_t])])])] time_i) → ((∃ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id ∧ (∃ (time_j : Rat), (observed "Create" [cls (.pub "sub".toUTF8), cls (.pub "dev".toUTF8), cls msg_id] time_j))) ∨ (∃ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C ∧ (∃ (msg_data : Message), InDomain sourceTheory.sig .msg msg_data ∧ (∃ (time_r : Rat), ((observed "Reveal" [cls msg_C, cls msg_data] time_r) ∧ (observed "Honest" [cls msg_C] time_i))))))))))) at claimed
  have h_9 := claimed m26.term m26.built m5.term m5.built m18.term m18.built 38
  have h_10 := h_9 (by
      exact (hasAction_sound (i := 37) (rep := rep) («as» := witness) (name := "Commit") (args := [m26.term, m5.term, (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "unsubTopic".toUTF8), m18.term])])])]) (by decide +kernel)))
  rcases h_10 with h_11 | h_12
  · obtain ⟨x_13, _, t_14, h_15⟩ := h_11
    rcases rowsA_Create h_15 with ⟨rfl, e_16, e_17, e_18⟩ | ⟨rfl, e_19, e_20, e_21⟩ | ⟨rfl, e_22, e_23, e_24⟩ | ⟨rfl, e_25, e_26, e_27⟩
    · exact absurd e_16 (distinctFreeMessages m51.term m50.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_19 (distinctFreeMessages m51.term m50.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_23 (distinctFreeMessages m28.term m27.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_25 (distinctFreeMessages m51.term m52.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · obtain ⟨x_28, _, x_29, _, t_30, ⟨h_31, h_32⟩⟩ := h_12
    exact (absent (steps := witness) (f := _) (by rfl) h_31).elim

#tamarin_check_axioms refutation

end GCPIOT.aliveness_serv_dev_UNSUBSCRIBE

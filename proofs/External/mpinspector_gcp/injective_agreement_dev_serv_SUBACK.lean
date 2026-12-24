import TamarinDyLean.ProtocolProofs.GroundSingle
import External.mpinspector_gcp.gcptamarin.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace GCPIOT.injective_agreement_dev_serv_SUBACK
open Tamarin.Semantics GroundExecution
open GCPIOT

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := GCPIOT.deep

private def m0 : Value sourceTheory.sig := .fresh 6
private def m1 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m2 : Value sourceTheory.sig := .pub "0"
private def m3 : Value sourceTheory.sig := .pub "?qos.1"
private def m4 : Value sourceTheory.sig := .fresh 14
private def m5 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m6 : Value sourceTheory.sig := .app "senc" [m5, m4] (by decide)
private def m7 : Value sourceTheory.sig := .app "senc" [m2, m4] (by decide)
private def m8 : Value sourceTheory.sig := .fresh 32
private def m9 : Value sourceTheory.sig := .fresh 7
private def m10 : Value sourceTheory.sig := .pub "$Server"
private def m11 : Value sourceTheory.sig := .pub "dev"
private def m12 : Value sourceTheory.sig := .pub "serv"
private def m13 : Value sourceTheory.sig := .pub "devId"
private def m14 : Value sourceTheory.sig := .app "pair" [m13, m9] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m12, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m11, m15] (by decide)
private def m17 : Value sourceTheory.sig := .pub "connack"
private def m18 : Value sourceTheory.sig := .app "pair" [m17, m7] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m12, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "pair" [m11, m19] (by decide)
private def m21 : Value sourceTheory.sig := .pub "subTopic"
private def m22 : Value sourceTheory.sig := .fresh 31
private def m23 : Value sourceTheory.sig := .app "pair" [m21, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m12, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m11, m24] (by decide)
private def m26 : Value sourceTheory.sig := .pub "suback"
private def m27 : Value sourceTheory.sig := .app "pair" [m26, m6] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m12, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m11, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m11, m9] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m12, m10] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m11, m14] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m12, m32] (by decide)
private def m34 : Value sourceTheory.sig := .pub "keyFmt"
private def m35 : Value sourceTheory.sig := .fresh 8
private def m36 : Value sourceTheory.sig := .app "pair" [m34, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m11, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m12, m37] (by decide)
private def m39 : Value sourceTheory.sig := .pub "projectId"
private def m40 : Value sourceTheory.sig := .pub "$projectId"
private def m41 : Value sourceTheory.sig := .app "pair" [m39, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m11, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m12, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m11, m23] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m12, m44] (by decide)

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
    -- reveal_tls_key
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("deviceId", 7), ("key", 14)],
        publicNames := [("Server", "$Server")] },
    publicName sourceTheory "0",
    publicName sourceTheory "?qos.1",
    construct sourceTheory "pair" [m2, m3] (by decide +kernel),
    observe sourceTheory m4,
    construct sourceTheory "senc" [m5, m4] (by decide +kernel),
    send sourceTheory m6,
    construct sourceTheory "senc" [m2, m4] (by decide +kernel),
    send sourceTheory m7,
    fresh sourceTheory 25,
    -- dev_send_connect
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("keyFmt", 8), ("session", 25), ("skDev", 6)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    -- dev_recv_connack
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("keyFmt", 8), ("session", 25), ("skDev", 6)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    fresh sourceTheory 31,
    fresh sourceTheory 32,
    -- dev_send_subscribe
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("keyFmt", 8), ("qos", 32), ("session", 25), ("skDev", 6), ("topic", 31)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    -- dev_recv_suback
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("keyFmt", 8), ("session", 25), ("skDev", 6), ("topic", 31)],
        messages := [("desiredQos", m8), ("qos", m3)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Commit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit" xs q) :
    (q = 21 ∧ xs = [cls m9.term, cls m10.term, cls m16.term]) ∨
    (q = 21 ∧ xs = [cls m9.term, cls m10.term, cls m20.term]) ∨
    (q = 25 ∧ xs = [cls m9.term, cls m10.term, cls m25.term]) ∨
    (q = 25 ∧ xs = [cls m9.term, cls m10.term, cls m29.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(21, [m9.term, m10.term, m16.term]), (21, [m9.term, m10.term, m20.term]), (25, [m9.term, m10.term, m25.term]), (25, [m9.term, m10.term, m29.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_Honest {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Honest" xs q) :
    (q = 20 ∧ xs = [cls m30.term]) ∨
    (q = 20 ∧ xs = [cls m31.term]) ∨
    (q = 21 ∧ xs = [cls m30.term]) ∨
    (q = 21 ∧ xs = [cls m31.term]) ∨
    (q = 24 ∧ xs = [cls m30.term]) ∨
    (q = 24 ∧ xs = [cls m31.term]) ∨
    (q = 25 ∧ xs = [cls m30.term]) ∨
    (q = 25 ∧ xs = [cls m31.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m30.term]), (20, [m31.term]), (21, [m30.term]), (21, [m31.term]), (24, [m30.term]), (24, [m31.term]), (25, [m30.term]), (25, [m31.term])] at hr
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

private theorem possibilities_Running {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Running" xs q) :
    (q = 20 ∧ xs = [cls m9.term, cls m10.term, cls m33.term]) ∨
    (q = 20 ∧ xs = [cls m9.term, cls m10.term, cls m38.term]) ∨
    (q = 20 ∧ xs = [cls m9.term, cls m10.term, cls m43.term]) ∨
    (q = 24 ∧ xs = [cls m9.term, cls m10.term, cls m45.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m9.term, m10.term, m33.term]), (20, [m9.term, m10.term, m38.term]), (20, [m9.term, m10.term, m43.term]), (24, [m9.term, m10.term, m45.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem rowsA_Running {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Running" [a0, a1, a2] q) :
    (q = 20 ∧ a0 = cls m9.term ∧ a1 = cls m10.term ∧ a2 = cls m33.term) ∨
    (q = 20 ∧ a0 = cls m9.term ∧ a1 = cls m10.term ∧ a2 = cls m38.term) ∨
    (q = 20 ∧ a0 = cls m9.term ∧ a1 = cls m10.term ∧ a2 = cls m43.term) ∨
    (q = 24 ∧ a0 = cls m9.term ∧ a1 = cls m10.term ∧ a2 = cls m45.term) := by
  rcases possibilities_Running h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inl ⟨hq, e0, e1, e2⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (⟨hq, e0, e1, e2⟩)))

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) GCPIOT.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x_0 _ x_1 _ t_2
  rintro h_3
  exact (absent (steps := witness) (f := _) (by rfl) h_3).elim

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) GCPIOT.Inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_x] time_i) → False)))
  intro x_4 _ t_5
  rintro h_6
  exact (absent (steps := witness) (f := _) (by rfl) h_6).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [GCPIOT.Equality.deep, GCPIOT.Inequality.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact law_Equality
  · exact law_Inequality

theorem refutation : ¬ GCPIOT.injective_agreement_dev_serv_SUBACK := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b → (∀ (msg_t : Message), InDomain sourceTheory.sig .msg msg_t → (∀ (time_i : Rat), ((observed "Commit" [cls msg_a, cls msg_b, cls (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "suback".toUTF8), msg_t])])])] time_i) → ((∃ (time_j : Rat), ((observed "Running" [cls msg_b, cls msg_a, cls (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "suback".toUTF8), msg_t])])])] time_j) ∧ ((time_j < time_i) ∧ (¬ (∃ (msg_a2 : Message), InDomain sourceTheory.sig .msg msg_a2 ∧ (∃ (msg_b2 : Message), InDomain sourceTheory.sig .msg msg_b2 ∧ (∃ (time_i2 : Rat), ((observed "Commit" [cls msg_a2, cls msg_b2, cls (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "suback".toUTF8), msg_t])])])] time_i2) ∧ (¬ (time_i2 = time_i)))))))))) ∨ (∃ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C ∧ (∃ (msg_data : Message), InDomain sourceTheory.sig .msg msg_data ∧ (∃ (time_r : Rat), ((observed "Reveal" [cls msg_C, cls msg_data] time_r) ∧ (observed "Honest" [cls msg_C] time_i))))))))))) at claimed
  have h_7 := claimed m9.term m9.built m10.term m10.built m6.term m6.built 25
  have h_8 := h_7 (by
      exact (hasAction_sound (i := 24) (rep := rep) («as» := witness) (name := "Commit") (args := [m9.term, m10.term, (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "suback".toUTF8), m6.term])])])]) (by decide +kernel)))
  rcases h_8 with h_9 | h_10
  · obtain ⟨t_11, ⟨h_12, ⟨h_13, h_14⟩⟩⟩ := h_9
    rcases rowsA_Running h_12 with ⟨rfl, e_15, e_16, e_17⟩ | ⟨rfl, e_18, e_19, e_20⟩ | ⟨rfl, e_21, e_22, e_23⟩ | ⟨rfl, e_24, e_25, e_26⟩
    · exact absurd e_15 (distinctFreeMessages m10.term m9.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_18 (distinctFreeMessages m10.term m9.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_21 (distinctFreeMessages m10.term m9.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_24 (distinctFreeMessages m10.term m9.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · obtain ⟨x_27, _, x_28, _, t_29, ⟨h_30, h_31⟩⟩ := h_10
    exact (absent (steps := witness) (f := _) (by rfl) h_30).elim

#tamarin_check_axioms refutation

end GCPIOT.injective_agreement_dev_serv_SUBACK

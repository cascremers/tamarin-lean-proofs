import TamarinDyLean.ProtocolProofs.GroundSingle
import External.mpinspector_gcp.gcptamarin.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace GCPIOT.aliveness_serv_dev_DISCONNECT
open Tamarin.Semantics GroundExecution
open GCPIOT

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := GCPIOT.deep

private def m0 : Value sourceTheory.sig := .fresh 6
private def m1 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m2 : Value sourceTheory.sig := .fresh 14
private def m3 : Value sourceTheory.sig := .pub "discon"
private def m4 : Value sourceTheory.sig := .app "senc" [m3, m2] (by decide)
private def m5 : Value sourceTheory.sig := .pub "$projectId"
private def m6 : Value sourceTheory.sig := .pub "$region"
private def m7 : Value sourceTheory.sig := .pub "$registryId"
private def m8 : Value sourceTheory.sig := .fresh 7
private def m9 : Value sourceTheory.sig := .app "pair" [m7, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "pair" [m6, m9] (by decide)
private def m11 : Value sourceTheory.sig := .app "pair" [m5, m10] (by decide)
private def m12 : Value sourceTheory.sig := .pub "unused"
private def m13 : Value sourceTheory.sig := .pub "time"
private def m14 : Value sourceTheory.sig := .app "pair" [m13, m5] (by decide)
private def m15 : Value sourceTheory.sig := .fresh 8
private def m16 : Value sourceTheory.sig := .app "jwt" [m14, m0, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m12, m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m11, m17] (by decide)
private def m19 : Value sourceTheory.sig := .app "senc" [m18, m2] (by decide)
private def m20 : Value sourceTheory.sig := .pub "$Server"
private def m21 : Value sourceTheory.sig := .pub "serv"
private def m22 : Value sourceTheory.sig := .pub "dev"
private def m23 : Value sourceTheory.sig := .pub "devId"
private def m24 : Value sourceTheory.sig := .app "pair" [m23, m8] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m22, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m21, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "keyFmt"
private def m28 : Value sourceTheory.sig := .app "jwt_fmt" [m16] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m22, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m21, m30] (by decide)
private def m32 : Value sourceTheory.sig := .pub "projectId"
private def m33 : Value sourceTheory.sig := .app "pair" [m32, m5] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m22, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m21, m34] (by decide)
private def m36 : Value sourceTheory.sig := .pub "dicon"
private def m37 : Value sourceTheory.sig := .app "pair" [m3, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m22, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m21, m38] (by decide)
private def m40 : Value sourceTheory.sig := .pub "con"
private def m41 : Value sourceTheory.sig := .app "jwt_verify" [m16, m14, m1] (by decide)
private def m42 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m22, m8] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m21, m20] (by decide)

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
    publicName sourceTheory "discon",
    observe sourceTheory m2,
    construct sourceTheory "senc" [m3, m2] (by decide +kernel),
    send sourceTheory m4,
    fresh sourceTheory 23,
    -- dev_send_connect
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("keyFmt", 8), ("session", 23), ("skDev", 6)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    observe sourceTheory m19,
    send sourceTheory m19,
    fresh sourceTheory 29,
    -- serv_send_connack
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("session", 29)],
        messages := [("password", m16), ("pkDev", m1)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    -- server_recv_disconnect
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("session", 29)],
        messages := [("pkDev", m1)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Commit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit" xs q) :
    (q = 20 ∧ xs = [cls m20.term, cls m8.term, cls m26.term]) ∨
    (q = 20 ∧ xs = [cls m20.term, cls m8.term, cls m31.term]) ∨
    (q = 20 ∧ xs = [cls m20.term, cls m8.term, cls m35.term]) ∨
    (q = 21 ∧ xs = [cls m20.term, cls m8.term, cls m39.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m20.term, m8.term, m26.term]), (20, [m20.term, m8.term, m31.term]), (20, [m20.term, m8.term, m35.term]), (21, [m20.term, m8.term, m39.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_Create {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Create" xs q) :
    (q = 16 ∧ xs = [cls m40.term, cls m22.term, cls m8.term]) ∨
    (q = 20 ∧ xs = [cls m40.term, cls m21.term, cls m20.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(16, [m40.term, m22.term, m8.term]), (20, [m40.term, m21.term, m20.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 20 ∧ xs = [cls m41.term, cls m42.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m41.term, m42.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Honest {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Honest" xs q) :
    (q = 16 ∧ xs = [cls m43.term]) ∨
    (q = 16 ∧ xs = [cls m44.term]) ∨
    (q = 20 ∧ xs = [cls m43.term]) ∨
    (q = 20 ∧ xs = [cls m44.term]) ∨
    (q = 21 ∧ xs = [cls m43.term]) ∨
    (q = 21 ∧ xs = [cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(16, [m43.term]), (16, [m44.term]), (20, [m43.term]), (20, [m44.term]), (21, [m43.term]), (21, [m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem rowsA_Create {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Create" [a0, a1, a2] q) :
    (q = 16 ∧ a0 = cls m40.term ∧ a1 = cls m22.term ∧ a2 = cls m8.term) ∨
    (q = 20 ∧ a0 = cls m40.term ∧ a1 = cls m21.term ∧ a2 = cls m20.term) := by
  rcases possibilities_Create h with ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inl ⟨hq, e0, e1, e2⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (⟨hq, e0, e1, e2⟩)

private theorem rowsA_Eq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Eq" [a0, a1] q) :
    (q = 20 ∧ a0 = cls m41.term ∧ a1 = cls m42.term) := by
  rcases possibilities_Eq h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) GCPIOT.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x_0 _ x_1 _ t_2
  rintro h_3
  rcases rowsA_Eq h_3 with ⟨rfl, e_4, e_5⟩
  exact Msg.cls_eq_iff.mp ((e_4.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m41.term = rep.repr m42.term)).trans (rep.sound _)))).trans e_5.symm)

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

theorem refutation : ¬ GCPIOT.aliveness_serv_dev_DISCONNECT := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b → (∀ (msg_t : Message), InDomain sourceTheory.sig .msg msg_t → (∀ (time_i : Rat), ((observed "Commit" [cls msg_a, cls msg_b, cls (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "discon".toUTF8), msg_t])])])] time_i) → ((∃ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id ∧ (∃ (time_j : Rat), (observed "Create" [cls (.pub "discon".toUTF8), cls (.pub "dev".toUTF8), cls msg_id] time_j))) ∨ (∃ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C ∧ (∃ (msg_data : Message), InDomain sourceTheory.sig .msg msg_data ∧ (∃ (time_r : Rat), ((observed "Reveal" [cls msg_C, cls msg_data] time_r) ∧ (observed "Honest" [cls msg_C] time_i))))))))))) at claimed
  have h_9 := claimed m20.term m20.built m8.term m8.built m36.term m36.built 21
  have h_10 := h_9 (by
      exact (hasAction_sound (i := 20) (rep := rep) («as» := witness) (name := "Commit") (args := [m20.term, m8.term, (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "discon".toUTF8), m36.term])])])]) (by decide +kernel)))
  rcases h_10 with h_11 | h_12
  · obtain ⟨x_13, _, t_14, h_15⟩ := h_11
    rcases rowsA_Create h_15 with ⟨rfl, e_16, e_17, e_18⟩ | ⟨rfl, e_19, e_20, e_21⟩
    · exact absurd e_16 (distinctFreeMessages m3.term m40.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd e_19 (distinctFreeMessages m3.term m40.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · obtain ⟨x_22, _, x_23, _, t_24, ⟨h_25, h_26⟩⟩ := h_12
    exact (absent (steps := witness) (f := _) (by rfl) h_25).elim

#tamarin_check_axioms refutation

end GCPIOT.aliveness_serv_dev_DISCONNECT

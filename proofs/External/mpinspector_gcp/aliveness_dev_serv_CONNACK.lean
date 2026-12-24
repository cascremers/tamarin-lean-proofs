import TamarinDyLean.ProtocolProofs.GroundSingle
import External.mpinspector_gcp.gcptamarin.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace GCPIOT.aliveness_dev_serv_CONNACK
open Tamarin.Semantics GroundExecution
open GCPIOT

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := GCPIOT.deep

private def m0 : Value sourceTheory.sig := .fresh 6
private def m1 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m2 : Value sourceTheory.sig := .fresh 14
private def m3 : Value sourceTheory.sig := .pub "0"
private def m4 : Value sourceTheory.sig := .app "senc" [m3, m2] (by decide)
private def m5 : Value sourceTheory.sig := .fresh 7
private def m6 : Value sourceTheory.sig := .pub "$Server"
private def m7 : Value sourceTheory.sig := .pub "dev"
private def m8 : Value sourceTheory.sig := .pub "serv"
private def m9 : Value sourceTheory.sig := .pub "devId"
private def m10 : Value sourceTheory.sig := .app "pair" [m9, m5] (by decide)
private def m11 : Value sourceTheory.sig := .app "pair" [m8, m10] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m7, m11] (by decide)
private def m13 : Value sourceTheory.sig := .pub "connack"
private def m14 : Value sourceTheory.sig := .app "pair" [m13, m4] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m8, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m7, m15] (by decide)
private def m17 : Value sourceTheory.sig := .pub "con"
private def m18 : Value sourceTheory.sig := .app "pair" [m7, m5] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m8, m6] (by decide)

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
    -- dev_send_connect
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("keyFmt", 8), ("session", 19), ("skDev", 6)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] },
    -- reveal_tls_key
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("deviceId", 7), ("key", 14)],
        publicNames := [("Server", "$Server")] },
    publicName sourceTheory "0",
    observe sourceTheory m2,
    construct sourceTheory "senc" [m3, m2] (by decide +kernel),
    send sourceTheory m4,
    -- dev_recv_connack
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("deviceId", 7), ("key", 14), ("keyFmt", 8), ("session", 19), ("skDev", 6)],
        publicNames := [("Server", "$Server"), ("projectId", "$projectId"), ("region", "$region"), ("registryId", "$registryId")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Commit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit" xs q) :
    (q = 17 ∧ xs = [cls m5.term, cls m6.term, cls m12.term]) ∨
    (q = 17 ∧ xs = [cls m5.term, cls m6.term, cls m16.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m5.term, m6.term, m12.term]), (17, [m5.term, m6.term, m16.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Create {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Create" xs q) :
    (q = 11 ∧ xs = [cls m17.term, cls m7.term, cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(11, [m17.term, m7.term, m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Honest {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Honest" xs q) :
    (q = 11 ∧ xs = [cls m18.term]) ∨
    (q = 11 ∧ xs = [cls m19.term]) ∨
    (q = 17 ∧ xs = [cls m18.term]) ∨
    (q = 17 ∧ xs = [cls m19.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(11, [m18.term]), (11, [m19.term]), (17, [m18.term]), (17, [m19.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem rowsA_Create {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Create" [a0, a1, a2] q) :
    (q = 11 ∧ a0 = cls m17.term ∧ a1 = cls m7.term ∧ a2 = cls m5.term) := by
  rcases possibilities_Create h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact ⟨hq, e0, e1, e2⟩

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

theorem refutation : ¬ GCPIOT.aliveness_dev_serv_CONNACK := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b → (∀ (msg_t : Message), InDomain sourceTheory.sig .msg msg_t → (∀ (time_i : Rat), ((observed "Commit" [cls msg_a, cls msg_b, cls (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "connack".toUTF8), msg_t])])])] time_i) → ((∃ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id ∧ (∃ (time_j : Rat), (observed "Create" [cls (.pub "con".toUTF8), cls (.pub "serv".toUTF8), cls msg_id] time_j))) ∨ (∃ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C ∧ (∃ (msg_data : Message), InDomain sourceTheory.sig .msg msg_data ∧ (∃ (time_r : Rat), ((observed "Reveal" [cls msg_C, cls msg_data] time_r) ∧ (observed "Honest" [cls msg_C] time_i))))))))))) at claimed
  have h_7 := claimed m5.term m5.built m6.term m6.built m4.term m4.built 17
  have h_8 := h_7 (by
      exact (hasAction_sound (i := 16) (rep := rep) («as» := witness) (name := "Commit") (args := [m5.term, m6.term, (.app "pair" [(.pub "dev".toUTF8), (.app "pair" [(.pub "serv".toUTF8), (.app "pair" [(.pub "connack".toUTF8), m4.term])])])]) (by decide +kernel)))
  rcases h_8 with h_9 | h_10
  · obtain ⟨x_11, _, t_12, h_13⟩ := h_9
    rcases rowsA_Create h_13 with ⟨rfl, e_14, e_15, e_16⟩
    exact absurd e_15 (distinctFreeMessages m8.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · obtain ⟨x_17, _, x_18, _, t_19, ⟨h_20, h_21⟩⟩ := h_10
    exact (absent (steps := witness) (f := _) (by rfl) h_20).elim

#tamarin_check_axioms refutation

end GCPIOT.aliveness_dev_serv_CONNACK

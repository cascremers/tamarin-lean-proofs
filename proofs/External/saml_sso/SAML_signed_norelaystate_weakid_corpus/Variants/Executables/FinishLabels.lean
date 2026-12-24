import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.executable_honest_all

namespace SAML_signed_norelaystate_weakid.FinishLabels
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
abbrev T := SAML_signed_norelaystate_weakid_Executables.deep

/-- The two public client names in the SP and IdP finish labels are absent
from those rules' premises. Register their status after the client session. -/
def witness : List (Application T) := executable_honest_all.witness ++
  [ fresh T 502,
    fresh T 503,
    GroundBindings.protocolStep T 0 (by decide) {publicNames := [("Agent", "$C.1")], fresh := [("ltk", 502), ("clientID", 503)]},
    GroundBindings.protocolStep T 1 (by decide) {publicNames := [("Agent", "$C.1")], fresh := [("ltk", 502)]},
    fresh T 504,
    fresh T 505,
    GroundBindings.protocolStep T 0 (by decide) {publicNames := [("Agent", "$C.2")], fresh := [("ltk", 504), ("clientID", 505)]},
    GroundBindings.protocolStep T 1 (by decide) {publicNames := [("Agent", "$C.2")], fresh := [("ltk", 504)]} ]

def m0 : Value T.sig := .pub "$SP"
private def m1 : Value T.sig := .fresh 28
def m6 : Value T.sig := .pub "$IdP"
private def m18 : Value T.sig := .fresh 48
private def m26 : Value T.sig := .fresh 94
private def m42 : Value T.sig := .fresh 87
private def m44 : Value T.sig := .fresh 62
def m87 : Value T.sig := .pub "$C.1"
def m88 : Value T.sig := .pub "$C.2"
private def m89 : Value T.sig := .pub "$C"

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV T.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Client_Starts_TLS {q : Rat} {xs : List (MsgE FV PV T.sig.equations)}
    (h : observed "Client_Starts_TLS" xs q) :
    (q = 12 ∧ xs = [cls m89.term, cls m0.term, cls m1.term]) ∨
    (q = 20 ∧ xs = [cls m89.term, cls m6.term, cls m18.term]) ∨
    (q = 27 ∧ xs = [cls m0.term, cls m6.term, cls m44.term]) ∨
    (q = 40 ∧ xs = [cls m89.term, cls m0.term, cls m42.term]) ∨
    (q = 44 ∧ xs = [cls m89.term, cls m6.term, cls m26.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(12, [m89.term, m0.term, m1.term]), (20, [m89.term, m6.term, m18.term]), (27, [m0.term, m6.term, m44.term]), (40, [m89.term, m0.term, m42.term]), (44, [m89.term, m6.term, m26.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_Compromise_Agent {q : Rat} {xs : List (MsgE FV PV T.sig.equations)}
    (h : observed "Compromise_Agent" xs q) :
    (q = 85 ∧ xs = [cls m87.term]) ∨
    (q = 89 ∧ xs = [cls m88.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(85, [m87.term]), (89, [m88.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Initialize_Agent {q : Rat} {xs : List (MsgE FV PV T.sig.equations)}
    (h : observed "Initialize_Agent" xs q) :
    (q = 3 ∧ xs = [cls m89.term]) ∨
    (q = 7 ∧ xs = [cls m0.term]) ∨
    (q = 17 ∧ xs = [cls m6.term]) ∨
    (q = 84 ∧ xs = [cls m87.term]) ∨
    (q = 88 ∧ xs = [cls m88.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(3, [m89.term]), (7, [m0.term]), (17, [m6.term]), (84, [m87.term]), (88, [m88.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_Initialize_Client {q : Rat} {xs : List (MsgE FV PV T.sig.equations)}
    (h : observed "Initialize_Client" xs q) :
    (q = 4 ∧ xs = [cls m89.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(4, [m89.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Initialize_IdP {q : Rat} {xs : List (MsgE FV PV T.sig.equations)}
    (h : observed "Initialize_IdP" xs q) :
    (q = 18 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Initialize_SP {q : Rat} {xs : List (MsgE FV PV T.sig.equations)}
    (h : observed "Initialize_SP" xs q) :
    (q = 8 ∧ xs = [cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Start_Client {q : Rat} {xs : List (MsgE FV PV T.sig.equations)}
    (h : observed "Start_Client" xs q) :
    (q = 46 ∧ xs = [cls m89.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(46, [m89.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Start_IdP {q : Rat} {xs : List (MsgE FV PV T.sig.equations)}
    (h : observed "Start_IdP" xs q) :
    (q = 57 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(57, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Start_SP {q : Rat} {xs : List (MsgE FV PV T.sig.equations)}
    (h : observed "Start_SP" xs q) :
    (q = 50 ∧ xs = [cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(50, [m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_Agent_Initializes_Once : Models T.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.Agent_Initializes_Once.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain T.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Initialize_Agent" [cls msg_A] time_i) ∧ (observed "Initialize_Agent" [cls msg_A] time_j)) → (time_i = time_j)))))
  intro msg_A _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Initialize_Agent h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Initialize_Agent h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m89.term ≠ cls m87.term :=
    distinctMessages m89.term m87.term (by decide +kernel)
  have apart1 : cls m89.term ≠ cls m88.term :=
    distinctMessages m89.term m88.term (by decide +kernel)
  have apart2 : cls m89.term ≠ cls m6.term :=
    distinctMessages m89.term m6.term (by decide +kernel)
  have apart3 : cls m89.term ≠ cls m0.term :=
    distinctMessages m89.term m0.term (by decide +kernel)
  have apart4 : cls m87.term ≠ cls m88.term :=
    distinctMessages m87.term m88.term (by decide +kernel)
  have apart5 : cls m87.term ≠ cls m6.term :=
    distinctMessages m87.term m6.term (by decide +kernel)
  have apart6 : cls m87.term ≠ cls m0.term :=
    distinctMessages m87.term m0.term (by decide +kernel)
  have apart7 : cls m88.term ≠ cls m6.term :=
    distinctMessages m88.term m6.term (by decide +kernel)
  have apart8 : cls m88.term ≠ cls m0.term :=
    distinctMessages m88.term m0.term (by decide +kernel)
  have apart9 : cls m6.term ≠ cls m0.term :=
    distinctMessages m6.term m0.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_No_Corrupt_to_Corrupt_TLS : Models T.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.No_Corrupt_to_Corrupt_TLS.deep := by
  intro θ _
  change (∀ (msg_C : Message), InDomain T.sig .msg msg_C → (∀ (msg_S : Message), InDomain T.sig .msg msg_S → (∀ (msg_id : Message), InDomain T.sig .msg msg_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), ((((observed "Client_Starts_TLS" [cls msg_C, cls msg_S, cls msg_id] time_i) ∧ (observed "Compromise_Agent" [cls msg_C] time_j)) ∧ (observed "Compromise_Agent" [cls msg_S] time_k)) → False)))))))
  intro msg_C _ msg_S _ msg_id _ time_i time_j time_k
  rintro ⟨⟨h0, h1⟩, h2⟩
  have rows_h0 := possibilities_Client_Starts_TLS h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Compromise_Agent h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have rows_h2 := possibilities_Compromise_Agent h2
  simp only [List.cons.injEq, and_true] at rows_h2
  have apart0 : cls m44.term ≠ cls m26.term :=
    distinctMessages m44.term m26.term (by decide +kernel)
  have apart1 : cls m44.term ≠ cls m18.term :=
    distinctMessages m44.term m18.term (by decide +kernel)
  have apart2 : cls m44.term ≠ cls m42.term :=
    distinctMessages m44.term m42.term (by decide +kernel)
  have apart3 : cls m44.term ≠ cls m1.term :=
    distinctMessages m44.term m1.term (by decide +kernel)
  have apart4 : cls m26.term ≠ cls m18.term :=
    distinctMessages m26.term m18.term (by decide +kernel)
  have apart5 : cls m26.term ≠ cls m42.term :=
    distinctMessages m26.term m42.term (by decide +kernel)
  have apart6 : cls m26.term ≠ cls m1.term :=
    distinctMessages m26.term m1.term (by decide +kernel)
  have apart7 : cls m18.term ≠ cls m42.term :=
    distinctMessages m18.term m42.term (by decide +kernel)
  have apart8 : cls m18.term ≠ cls m1.term :=
    distinctMessages m18.term m1.term (by decide +kernel)
  have apart9 : cls m42.term ≠ cls m1.term :=
    distinctMessages m42.term m1.term (by decide +kernel)
  have apart10 : cls m89.term ≠ cls m87.term :=
    distinctMessages m89.term m87.term (by decide +kernel)
  have apart11 : cls m89.term ≠ cls m88.term :=
    distinctMessages m89.term m88.term (by decide +kernel)
  have apart12 : cls m89.term ≠ cls m0.term :=
    distinctMessages m89.term m0.term (by decide +kernel)
  have apart13 : cls m87.term ≠ cls m88.term :=
    distinctMessages m87.term m88.term (by decide +kernel)
  have apart14 : cls m87.term ≠ cls m6.term :=
    distinctMessages m87.term m6.term (by decide +kernel)
  have apart15 : cls m87.term ≠ cls m0.term :=
    distinctMessages m87.term m0.term (by decide +kernel)
  have apart16 : cls m88.term ≠ cls m6.term :=
    distinctMessages m88.term m6.term (by decide +kernel)
  have apart17 : cls m88.term ≠ cls m0.term :=
    distinctMessages m88.term m0.term (by decide +kernel)
  have apart18 : cls m6.term ≠ cls m0.term :=
    distinctMessages m6.term m0.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_Client : Models T.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_Client.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain T.sig .msg msg_A → (∀ (msg_B : Message), InDomain T.sig .msg msg_B → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Initialize_Client" [cls msg_A] time_i) ∧ (observed "Initialize_Client" [cls msg_B] time_j)) → ((EqE T.sig.equations msg_A msg_B) ∧ (time_i = time_j)))))))
  intro msg_A _ msg_B _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Initialize_Client h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Initialize_Client h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_SP : Models T.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_SP.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain T.sig .msg msg_A → (∀ (msg_B : Message), InDomain T.sig .msg msg_B → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Initialize_SP" [cls msg_A] time_i) ∧ (observed "Initialize_SP" [cls msg_B] time_j)) → ((EqE T.sig.equations msg_A msg_B) ∧ (time_i = time_j)))))))
  intro msg_A _ msg_B _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Initialize_SP h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Initialize_SP h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_IdP : Models T.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_IdP.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain T.sig .msg msg_A → (∀ (msg_B : Message), InDomain T.sig .msg msg_B → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Initialize_IdP" [cls msg_A] time_i) ∧ (observed "Initialize_IdP" [cls msg_B] time_j)) → ((EqE T.sig.equations msg_A msg_B) ∧ (time_i = time_j)))))))
  intro msg_A _ msg_B _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Initialize_IdP h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Initialize_IdP h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_Client_Session : Models T.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_Client_Session.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain T.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Start_Client" [cls msg_A] time_i) ∧ (observed "Start_Client" [cls msg_A] time_j)) → (time_i = time_j)))))
  intro msg_A _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Start_Client h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Start_Client h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_SP_Session : Models T.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_SP_Session.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain T.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Start_SP" [cls msg_A] time_i) ∧ (observed "Start_SP" [cls msg_A] time_j)) → (time_i = time_j)))))
  intro msg_A _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Start_SP h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Start_SP h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_IdP_Session : Models T.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_IdP_Session.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain T.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Start_IdP" [cls msg_A] time_i) ∧ (observed "Start_IdP" [cls msg_A] time_j)) → (time_i = time_j)))))
  intro msg_A _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Start_IdP h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Start_IdP h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

theorem admissible : T.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTrace witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [SAML_signed_norelaystate_weakid_Executables.Agent_Initializes_Once.deep, SAML_signed_norelaystate_weakid_Executables.No_Corrupt_to_Corrupt_TLS.deep, SAML_signed_norelaystate_weakid_Executables.One_Client.deep, SAML_signed_norelaystate_weakid_Executables.One_SP.deep, SAML_signed_norelaystate_weakid_Executables.One_IdP.deep, SAML_signed_norelaystate_weakid_Executables.One_Client_Session.deep, SAML_signed_norelaystate_weakid_Executables.One_SP_Session.deep, SAML_signed_norelaystate_weakid_Executables.One_IdP_Session.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_Agent_Initializes_Once
  · exact law_No_Corrupt_to_Corrupt_TLS
  · exact law_One_Client
  · exact law_One_SP
  · exact law_One_IdP
  · exact law_One_Client_Session
  · exact law_One_SP_Session
  · exact law_One_IdP_Session

end SAML_signed_norelaystate_weakid.FinishLabels

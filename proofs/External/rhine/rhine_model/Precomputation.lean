import External.rhine.rhine_model.Trace

namespace RHINE_Protocol_NSDI23_Revision.Precomputation
open Tamarin.Semantics GroundExecution
open RHINE_Protocol_NSDI23_Revision

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := RHINE_Protocol_NSDI23_Revision.deep

private def m0 : Value sourceTheory.sig := .fresh 5
private def m1 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m2 : Value sourceTheory.sig := .fresh 10
private def m3 : Value sourceTheory.sig := .app "pk" [m2] (by decide)
private def m4 : Value sourceTheory.sig := .pub "T0"
private def m5 : Value sourceTheory.sig := .app "epoch" [m4] (by decide)
private def m6 : Value sourceTheory.sig := .pub "RCert"
private def m7 : Value sourceTheory.sig := .pub "TBSCert"
private def m8 : Value sourceTheory.sig := .pub "Parent"
private def m9 : Value sourceTheory.sig := .app "zone" [m8] (by decide)
private def m10 : Value sourceTheory.sig := .pub "$P"
private def m11 : Value sourceTheory.sig := .fresh 15
private def m12 : Value sourceTheory.sig := .app "pk" [m11] (by decide)
private def m13 : Value sourceTheory.sig := .pub "$CA"
private def m14 : Value sourceTheory.sig := .app "pair" [m12, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m10, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m9, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m7, m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "$L1"
private def m19 : Value sourceTheory.sig := .pub "$L2"
private def m20 : Value sourceTheory.sig := .app "pair" [m18, m19] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m17, m20] (by decide)
private def m22 : Value sourceTheory.sig := .fresh 0
private def m23 : Value sourceTheory.sig := .app "sign" [m21, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m21, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m6, m24] (by decide)
private def m26 : Value sourceTheory.sig := .pub "ChildX"
private def m27 : Value sourceTheory.sig := .app "zone" [m26] (by decide)
private def m28 : Value sourceTheory.sig := .fresh 24
private def m29 : Value sourceTheory.sig := .app "pk" [m28] (by decide)
private def m30 : Value sourceTheory.sig := .pub "Role_Zone"
private def m31 : Value sourceTheory.sig := .pub "Role_CA"
private def m32 : Value sourceTheory.sig := .pub "Role_Logger"
private def m33 : Value sourceTheory.sig := .pub "$C"
private def m34 : Value sourceTheory.sig := .pub "Parent_Init"
private def m35 : Value sourceTheory.sig := .pub "Child_Init"
private def m36 : Value sourceTheory.sig := .app "pair" [m35, m28] (by decide)
private def m37 : Value sourceTheory.sig := .pub "Child_Key_Registered"
private def m38 : Value sourceTheory.sig := .app "pair" [m37, m27] (by decide)

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 0)],
        publicNames := [("A", "$CA")] },
    fresh sourceTheory 5,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 5)],
        publicNames := [("A", "$L1")] },
    fresh sourceTheory 10,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 10)],
        publicNames := [("A", "$L2")] },
    fresh sourceTheory 15,
    -- Parent_Init
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("skCA", 0), ("zskP", 15)],
        messages := [("pkL1", m1), ("pkL2", m3)],
        publicNames := [("CA", "$CA"), ("L1", "$L1"), ("L2", "$L2"), ("P", "$P")] },
    fresh sourceTheory 24,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 24)],
        publicNames := [("C", "$C")] },
    -- Child_Init_Select_T0_X
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("zskC", 24)],
        publicNames := [("C", "$C")] },
    -- Parent_ChildRegister
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("zskP", 15)],
        messages := [("epoch", m5), ("rcP", m25), ("zone", m27), ("zpkC", m29)],
        publicNames := [("C", "$C"), ("P", "$P")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_IsType {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IsType" xs q) :
    (q = 8 ∧ xs = [cls m30.term, cls m10.term]) ∨
    (q = 8 ∧ xs = [cls m31.term, cls m13.term]) ∨
    (q = 8 ∧ xs = [cls m32.term, cls m18.term]) ∨
    (q = 8 ∧ xs = [cls m32.term, cls m19.term]) ∨
    (q = 10 ∧ xs = [cls m30.term, cls m33.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m30.term, m10.term]), (8, [m31.term, m13.term]), (8, [m32.term, m18.term]), (8, [m32.term, m19.term]), (10, [m30.term, m33.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_KeyGen {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyGen" xs q) :
    (q = 2 ∧ xs = [cls m13.term, cls m22.term]) ∨
    (q = 4 ∧ xs = [cls m18.term, cls m0.term]) ∨
    (q = 6 ∧ xs = [cls m19.term, cls m2.term]) ∨
    (q = 10 ∧ xs = [cls m33.term, cls m28.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m13.term, m22.term]), (4, [m18.term, m0.term]), (6, [m19.term, m2.term]), (10, [m33.term, m28.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_NotEq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NotEq" xs q) :
    (q = 8 ∧ xs = [cls m13.term, cls m18.term]) ∨
    (q = 8 ∧ xs = [cls m13.term, cls m19.term]) ∨
    (q = 8 ∧ xs = [cls m18.term, cls m19.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m13.term, m18.term]), (8, [m13.term, m19.term]), (8, [m18.term, m19.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 8 ∧ xs = [cls m34.term]) ∨
    (q = 10 ∧ xs = [cls m36.term]) ∨
    (q = 12 ∧ xs = [cls m38.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m34.term]), (10, [m36.term]), (12, [m38.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Inequality.deep := by
  intro θ _
  change (¬ (∃ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x ∧ (∃ (time_i : Rat), (observed "NotEq" [cls msg_x, cls msg_x] time_i))))
  rintro ⟨msg_x, _, time_i, h0⟩
  have rows_h0 := possibilities_NotEq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m13.term ≠ cls m18.term :=
    distinctMessages m13.term m18.term (by decide +kernel)
  have apart1 : cls m13.term ≠ cls m19.term :=
    distinctMessages m13.term m19.term (by decide +kernel)
  have apart2 : cls m18.term ≠ cls m19.term :=
    distinctMessages m18.term m19.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.OnlyOnce.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_x] time_i) ∧ (observed "OnlyOnce" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro msg_x _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OnlyOnce h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OnlyOnce h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m36.term ≠ cls m38.term :=
    distinctMessages m36.term m38.term (by decide +kernel)
  have apart1 : cls m36.term ≠ cls m34.term :=
    distinctMessages m36.term m34.term (by decide +kernel)
  have apart2 : cls m38.term ≠ cls m34.term :=
    distinctMessages m38.term m34.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_TypesDistinct : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.TypesDistinct.deep := by
  intro θ _
  change (∀ (msg_type1 : Message), InDomain sourceTheory.sig .msg msg_type1 → (∀ (msg_type2 : Message), InDomain sourceTheory.sig .msg msg_type2 → (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "IsType" [cls msg_type1, cls msg_A] time_i) ∧ (observed "IsType" [cls msg_type2, cls msg_A] time_j)) → (EqE sourceTheory.sig.equations msg_type1 msg_type2)))))))
  intro msg_type1 _ msg_type2 _ msg_A _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_IsType h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_IsType h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m31.term ≠ cls m32.term :=
    distinctMessages m31.term m32.term (by decide +kernel)
  have apart1 : cls m31.term ≠ cls m30.term :=
    distinctMessages m31.term m30.term (by decide +kernel)
  have apart2 : cls m32.term ≠ cls m30.term :=
    distinctMessages m32.term m30.term (by decide +kernel)
  have apart3 : cls m33.term ≠ cls m13.term :=
    distinctMessages m33.term m13.term (by decide +kernel)
  have apart4 : cls m33.term ≠ cls m18.term :=
    distinctMessages m33.term m18.term (by decide +kernel)
  have apart5 : cls m33.term ≠ cls m19.term :=
    distinctMessages m33.term m19.term (by decide +kernel)
  have apart6 : cls m33.term ≠ cls m10.term :=
    distinctMessages m33.term m10.term (by decide +kernel)
  have apart7 : cls m13.term ≠ cls m18.term :=
    distinctMessages m13.term m18.term (by decide +kernel)
  have apart8 : cls m13.term ≠ cls m19.term :=
    distinctMessages m13.term m19.term (by decide +kernel)
  have apart9 : cls m13.term ≠ cls m10.term :=
    distinctMessages m13.term m10.term (by decide +kernel)
  have apart10 : cls m18.term ≠ cls m19.term :=
    distinctMessages m18.term m19.term (by decide +kernel)
  have apart11 : cls m18.term ≠ cls m10.term :=
    distinctMessages m18.term m10.term (by decide +kernel)
  have apart12 : cls m19.term ≠ cls m10.term :=
    distinctMessages m19.term m10.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_SingleKeyPerName : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.SingleKeyPerName.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_ltk1 : Message), InDomain sourceTheory.sig .msg msg_ltk1 → (∀ (msg_ltk2 : Message), InDomain sourceTheory.sig .msg msg_ltk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "KeyGen" [cls msg_A, cls msg_ltk1] time_i) ∧ (observed "KeyGen" [cls msg_A, cls msg_ltk2] time_j)) → (time_i = time_j)))))))
  intro msg_A _ msg_ltk1 _ msg_ltk2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_KeyGen h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_KeyGen h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m0.term ≠ cls m2.term :=
    distinctMessages m0.term m2.term (by decide +kernel)
  have apart1 : cls m0.term ≠ cls m22.term :=
    distinctMessages m0.term m22.term (by decide +kernel)
  have apart2 : cls m0.term ≠ cls m28.term :=
    distinctMessages m0.term m28.term (by decide +kernel)
  have apart3 : cls m2.term ≠ cls m22.term :=
    distinctMessages m2.term m22.term (by decide +kernel)
  have apart4 : cls m2.term ≠ cls m28.term :=
    distinctMessages m2.term m28.term (by decide +kernel)
  have apart5 : cls m22.term ≠ cls m28.term :=
    distinctMessages m22.term m28.term (by decide +kernel)
  have apart6 : cls m33.term ≠ cls m13.term :=
    distinctMessages m33.term m13.term (by decide +kernel)
  have apart7 : cls m33.term ≠ cls m18.term :=
    distinctMessages m33.term m18.term (by decide +kernel)
  have apart8 : cls m33.term ≠ cls m19.term :=
    distinctMessages m33.term m19.term (by decide +kernel)
  have apart9 : cls m13.term ≠ cls m18.term :=
    distinctMessages m13.term m18.term (by decide +kernel)
  have apart10 : cls m13.term ≠ cls m19.term :=
    distinctMessages m13.term m19.term (by decide +kernel)
  have apart11 : cls m18.term ≠ cls m19.term :=
    distinctMessages m18.term m19.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_Naming_Structure : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Naming_Structure.deep := by
  intro θ _
  change (∀ (msg_zone : Message), InDomain sourceTheory.sig .msg msg_zone → (∀ (msg_name : Message), InDomain sourceTheory.sig .msg msg_name → (∀ (time_i : Rat), ((observed "NameInZone" [cls msg_zone, cls msg_name] time_i) → (((EqE sourceTheory.sig.equations msg_zone (.app "zone" [(.pub "Parent".toUTF8)])) ∧ (EqE sourceTheory.sig.equations msg_name (.app "name" [(.pub "NameX".toUTF8)]))) ∨ ((EqE sourceTheory.sig.equations msg_zone (.app "zone" [(.pub "ChildX".toUTF8)])) ∧ (EqE sourceTheory.sig.equations msg_name (.app "name" [(.pub "NameX".toUTF8)]))))))))
  intro msg_zone _ msg_name _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTrace witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [RHINE_Protocol_NSDI23_Revision.Equality.deep, RHINE_Protocol_NSDI23_Revision.Inequality.deep, RHINE_Protocol_NSDI23_Revision.OnlyOnce.deep, RHINE_Protocol_NSDI23_Revision.TypesDistinct.deep, RHINE_Protocol_NSDI23_Revision.SingleKeyPerName.deep, RHINE_Protocol_NSDI23_Revision.Naming_Structure.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_Equality
  · exact law_Inequality
  · exact law_OnlyOnce
  · exact law_TypesDistinct
  · exact law_SingleKeyPerName
  · exact law_Naming_Structure

theorem proof : RHINE_Protocol_NSDI23_Revision.Precomputation := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m5.term, m5.built, m27.term, m27.built, m10.term, m10.built, m33.term, m33.built, m29.term, m29.built, 12,
    ⟨12, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩⟩

#tamarin_check_axioms proof

end RHINE_Protocol_NSDI23_Revision.Precomputation

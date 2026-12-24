import External.matter_case.case.Variants.LKGT.ExpirySession

namespace MatterCASE.expiry_executable
open Tamarin.Semantics GroundExecution ExpirySession
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Commit_R {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit_R" xs q) :
    (q = 27 ∧ xs = [cls m10.term, cls m2.term, cls m4.term, cls m21.term, cls m38.term, cls m99.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m10.term, m2.term, m4.term, m21.term, m38.term, m99.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 24 ∧ xs = [cls m100.term, cls m101.term]) ∨
    (q = 24 ∧ xs = [cls m102.term, cls m101.term]) ∨
    (q = 27 ∧ xs = [cls m103.term, cls m101.term]) ∨
    (q = 27 ∧ xs = [cls m104.term, cls m101.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m100.term, m101.term]), (24, [m102.term, m101.term]), (27, [m103.term, m101.term]), (27, [m104.term, m101.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_NOC_Expired {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NOC_Expired" xs q) :
    (q = 28 ∧ xs = [cls m2.term]) ∨
    (q = 29 ∧ xs = [cls m10.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(28, [m2.term]), (29, [m10.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 28 ∧ xs = [cls m106.term]) ∨
    (q = 29 ∧ xs = [cls m107.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(28, [m106.term]), (29, [m107.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Running_I {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Running_I" xs q) :
    (q = 24 ∧ xs = [cls m2.term, cls m10.term, cls m4.term, cls m21.term, cls m38.term, cls m112.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m2.term, m10.term, m4.term, m21.term, m38.term, m112.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UseOwn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseOwn" xs q) :
    (q = 14 ∧ xs = [cls m2.term]) ∨
    (q = 21 ∧ xs = [cls m10.term]) ∨
    (q = 24 ∧ xs = [cls m2.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m2.term]), (21, [m10.term]), (24, [m2.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_UseValid {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseValid" xs q) :
    (q = 24 ∧ xs = [cls m2.term, cls m10.term]) ∨
    (q = 27 ∧ xs = [cls m10.term, cls m2.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m2.term, m10.term]), (27, [m10.term, m2.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) MatterCASE.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  have rows_h0 := possibilities_Eq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have verified1 : cls m104.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m79.term else m1.term))
  have verified2 : cls m102.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m46.term else m28.term))
  have verified3 : cls m103.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m7.term else m0.term))
  have verified4 : cls m100.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m31.term else m0.term))
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) MatterCASE.OnlyOnce.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_x] time_i) ∧ (observed "OnlyOnce" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro msg_x _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OnlyOnce h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OnlyOnce h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m106.term ≠ cls m107.term :=
    distinctFreeMessages m106.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_clock_after_expiry : Models sourceTheory.sig (actionsTrace witness) MatterCASE.clock_after_expiry.deep := by
  intro θ _
  change (∀ (msg_v : Message), InDomain sourceTheory.sig .msg msg_v → (∀ (msg_n : Message), InDomain sourceTheory.sig .msg msg_n → (∀ (time_k : Rat), ((observed "KnowsExpired" [cls msg_v, cls msg_n] time_k) → (∃ (time_e : Rat), ((observed "NOC_Expired" [cls msg_n] time_e) ∧ (time_e < time_k)))))))
  intro msg_v _ msg_n _ time_k
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_check_with_own_clock : Models sourceTheory.sig (actionsTrace witness) MatterCASE.check_with_own_clock.deep := by
  intro θ _
  change (∀ (msg_v : Message), InDomain sourceTheory.sig .msg msg_v → (∀ (msg_n : Message), InDomain sourceTheory.sig .msg msg_n → (∀ (time_c : Rat), (∀ (time_k : Rat), (((observed "UseValid" [cls msg_v, cls msg_n] time_c) ∧ (observed "KnowsExpired" [cls msg_v, cls msg_n] time_k)) → (time_c < time_k))))))
  intro msg_v _ msg_n _ time_c time_k
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h1).elim

private theorem law_own_check_with_own_clock : Models sourceTheory.sig (actionsTrace witness) MatterCASE.own_check_with_own_clock.deep := by
  intro θ _
  change (∀ (msg_n : Message), InDomain sourceTheory.sig .msg msg_n → (∀ (time_u : Rat), (∀ (time_k : Rat), (((observed "UseOwn" [cls msg_n] time_u) ∧ (observed "KnowsExpired" [cls msg_n, cls msg_n] time_k)) → (time_u < time_k)))))
  intro msg_n _ time_u time_k
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h1).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [MatterCASE.Equality.deep, MatterCASE.OnlyOnce.deep, MatterCASE.clock_after_expiry.deep, MatterCASE.check_with_own_clock.deep, MatterCASE.own_check_with_own_clock.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact law_Equality
  · exact law_OnlyOnce
  · exact law_clock_after_expiry
  · exact law_check_with_own_clock
  · exact law_own_check_with_own_clock

theorem proof : MatterCASE.expiry_executable := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m10.term, m10.built, m2.term, m2.built, m4.term, m4.built, m21.term, m21.built, m38.term, m38.built, m117.term, m117.built, 27, 24, 28, 29,
    ⟨(hasAction_sound (i := 26) (rep := rep) («as» := witness) (name := "Commit_R") (args := [m10.term, m2.term, m4.term, m21.term, m38.term, m117.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 23) (rep := rep) («as» := witness) (name := "Running_I") (args := [m2.term, m10.term, m4.term, m21.term, m38.term, m117.term]) (by decide +kernel)), ⟨(by decide : (24 : Rat) < 27), ⟨(hasAction_sound (i := 27) (rep := rep) («as» := witness) (name := "NOC_Expired") (args := [m2.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 28) (rep := rep) («as» := witness) (name := "NOC_Expired") (args := [m10.term]) (by decide +kernel)), ⟨(by decide : (27 : Rat) < 28), ⟨(by decide : (27 : Rat) < 29), ⟨(by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), (by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end MatterCASE.expiry_executable

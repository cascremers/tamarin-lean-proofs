import External.one_for_all.output_cases_generated.EntryTable

namespace testcases.Aggregate
open Tamarin.Semantics GroundExecution BagObservation
open scoped Classical

theorem equalRepresentative {x y : M} (h : rep.repr x = rep.repr y) : cls x = cls y :=
  (rep.sound x).symm.trans ((congrArg cls h).trans (rep.sound y))

private theorem sigNumber (s n : M) : countAt E [1] (pair s n) (cls n) = 1 := by
  rw [countAt_pair]; simp [field,actual]

private theorem msgNumber (m k n : M) : countAt E [1,1] (pair m (pair k n)) (cls n) = 1 := by
  rw [countAt_pair]
  have shape : ((model FV PV E).eval (pair k n)).2 = .node "pair" [(model FV PV E).eval k,(model FV PV E).eval n] := rfl
  simp [field,shape,actual]

theorem multiTrue {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    (es : List Entry) (large : 2 ≤ es.length) (distinct : (es.map numberImage).Nodup)
    (only : Only tr (agg (table .sig es)) (table .msg es) truth)
    (sigSplit : ∀ e ∈ es, cls (table .sig es) = cls (union (component (Side.sig.parts e)) e.sigRest.term))
    (msgSplit : ∀ e ∈ es, cls (table .msg es) = cls (union (component (Side.msg.parts e)) e.msgRest.term))
    (secure : ∀ e ∈ es, (∀ t, ¬ observed tr "RegisterHonestKey" [cls (pk e.key.term)] t) ∨ cls (sign e.msg.term e.key.term) = cls e.si.term)
    (apart : Models sourceTheory.sig tr testcases.NotEqual.deep) : sourceTheory.IsAdmissibleTrace tr := by
  have ne : es ≠ [] := by rintro rfl; simp at large
  obtain ⟨sa,sb,hs⟩ := tableIsSum .sig large
  obtain ⟨ma,mb,hm⟩ := tableIsSum .msg large
  have noSig (a b : M) (y z : Q) (t : Rat) (h : observed tr "VerifyAgg" [cls (agg (pair a b)),y,z] t) : False := by
    have wrong := (aggPart (fields (only _ t h)).1).symm
    rw [hs] at wrong
    exact union_ne_pair _ _ _ _ wrong
  have noMsg (x : Q) (a b : M) (z : Q) (t : Rat) (h : observed tr "VerifyAgg" [x,cls (pair a b),z] t) : False := by
    have wrong := (fields (only _ t h)).2.1.symm
    rw [hm] at wrong
    exact union_ne_pair _ _ _ _ wrong
  refine ⟨valid, ?_⟩
  intro r hr
  change r ∈ [testcases.Verification_Correctness_morePrecise.deep, testcases.Verification_Secure.deep,
    testcases.Consistency.deep, testcases.OneSignaturePerMessageKeyPair.deep,
    testcases.OneMessageKeyPairPerSignature.deep, testcases.Verification_Secure_OneSignature.deep,
    testcases.OneSignaturePerMessageKeyPair_OneSignature.deep, testcases.OneMessageKeyPairPerSignature_OneSignature.deep,
    testcases.NumbersSignatureUnique.deep, testcases.NumbersMessageUnique.deep,
    testcases.NumbersSignatureUnique_TwoSignatures.deep, testcases.NumbersMessageUnique_TwoSignatures.deep,
    testcases.NotEqual.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro θ _ _ _ _ _ t h
    exact (true_ne_false (fields (only _ t h)).2.2.symm).elim
  · intro θ _ si _ sr _ m _ key _ nr _ mr _ t h
    have data := fields (only _ t h)
    obtain ⟨s, hs, siEq, sn⟩ := sideMember .sig ne (aggPart data.1)
    obtain ⟨e, he, msgEq, more⟩ := sideMember .msg ne data.2.1
    have pairEq := pairParts more
    have number : cls s.nr.term = cls e.nr.term := sn.symm.trans pairEq.2
    obtain rfl := entryDetermined distinct hs he number
    have pkEq : cls (pk key) = cls (pk s.key.term) := pairEq.1
    rcases secure s hs with absent | signed
    · left
      rintro ⟨u, reg⟩
      change observed tr "RegisterHonestKey" [cls (pk key)] u at reg
      exact absent u (pkEq ▸ reg)
    · apply Or.inr
      apply Msg.cls_eq_iff.mp
      have rebuilt : cls (sign m key) = cls (sign s.msg.term s.key.term) :=
        Msg.cls_eq_iff.mpr ((EqE.cong "sign" [] [key] (Msg.cls_eq_iff.mp msgEq)).trans
          (EqE.cong "sign" [s.msg.term] [] (Msg.cls_eq_iff.mp (pkPart pkEq))))
      exact rebuilt.trans (signed.trans siEq.symm)
  · intro θ _ _ _ _ _ _ _ _ _ t u h
    exact Msg.cls_eq_iff.mp ((fields (only _ t h.1)).2.2.trans (fields (only _ u h.2)).2.2.symm)
  · intro θ _ aggregate _ m _ key _ nr _ mr _ t h
    have data := fields (only _ t h)
    obtain ⟨e, he, _, more⟩ := sideMember .msg ne data.2.1
    have num : cls nr = cls e.nr.term := (pairParts more).2
    refine ⟨e.si.term, e.si.built, e.sigRest.term, e.sigRest.built, ?_⟩
    have swapped : cls (union (pair e.si.term nr) e.sigRest.term) = cls (table .sig es) :=
      (Msg.cls_eq_iff.mpr (EqE.cong "union" [] [e.sigRest.term] (Msg.cls_eq_iff.mp (pairClassCong rfl num)))).trans (sigSplit e he).symm
    have eq : cls (agg (union (pair e.si.term nr) e.sigRest.term)) = cls aggregate := (unaryCong "agg" swapped).trans data.1.symm
    change observed tr "VerifyAgg" [cls (agg (union (pair e.si.term nr) e.sigRest.term)),cls (union (triple m key nr) mr),cls truth] t
    rw [eq]
    exact h
  · intro θ _ si _ sr _ nr _ payload _ t h
    have data := fields (only _ t h)
    obtain ⟨e, he, _, num⟩ := sideMember .sig ne (aggPart data.1)
    refine ⟨e.msg.term, e.msg.built, e.key.term, e.key.built, e.msgRest.term, e.msgRest.built, Msg.cls_eq_iff.mp ?_⟩
    have rest : cls (component (Side.msg.parts e)) = cls (triple e.msg.term e.key.term nr) :=
      pairClassCong rfl (pairClassCong rfl num.symm)
    exact data.2.1.trans ((msgSplit e he).trans (Msg.cls_eq_iff.mpr
      (EqE.cong "union" [] [e.msgRest.term] (Msg.cls_eq_iff.mp rest))))
  · intro θ _ _ _ _ _ _ _ _ _ t h
    exact (noSig _ _ _ _ t h).elim
  · intro θ _ _ _ _ _ _ _ _ _ t h
    exact (noMsg _ _ _ _ t h).elim
  · intro θ _ _ _ _ _ _ _ t h
    exact (noSig _ _ _ _ t h).elim
  · intro θ _
    rintro ⟨si, _, sj, _, nr, _, rem, _, _, _, t, h⟩
    have same := aggPart (fields (only _ t h)).1
    have two := countAt_congr observationOK [1] same (cls nr)
    change countAt E [1] (union (union (pair si nr) (pair sj nr)) rem) (cls nr) = _ at two
    rw [countAt_union, countAt_union, sigNumber, sigNumber] at two
    have cap := tableBound .sig ne distinct (cls nr)
    change countAt E [1] (table .sig es) (cls nr) ≤ 1 at cap
    omega
  · intro θ _
    rintro ⟨_, _, m, _, k, _, nr, _, n, _, l, _, rem, _, t, h⟩
    have two := countAt_congr observationOK [1,1] (fields (only _ t h)).2.1 (cls nr)
    change countAt E [1,1] (union (union (pair m (pair k nr)) (pair n (pair l nr))) rem) (cls nr) = _ at two
    rw [countAt_union, countAt_union, msgNumber, msgNumber] at two
    have cap := tableBound .msg ne distinct (cls nr)
    change countAt E [1,1] (table .msg es) (cls nr) ≤ 1 at cap
    omega
  · intro θ _
    rintro ⟨si, _, sj, _, nr, _, _, _, t, h⟩
    have two := countAt_congr observationOK [1] (aggPart (fields (only _ t h)).1) (cls nr)
    change countAt E [1] (union (pair si nr) (pair sj nr)) (cls nr) = _ at two
    rw [countAt_union, sigNumber, sigNumber] at two
    have cap := tableBound .sig ne distinct (cls nr)
    change countAt E [1] (table .sig es) (cls nr) ≤ 1 at cap
    omega
  · intro θ _
    rintro ⟨_, _, m, _, k, _, nr, _, n, _, l, _, t, h⟩
    have two := countAt_congr observationOK [1,1] (fields (only _ t h)).2.1 (cls nr)
    change countAt E [1,1] (union (pair m (pair k nr)) (pair n (pair l nr))) (cls nr) = _ at two
    rw [countAt_union, msgNumber, msgNumber] at two
    have cap := tableBound .msg ne distinct (cls nr)
    change countAt E [1,1] (table .msg es) (cls nr) ≤ 1 at cap
    omega
  · exact apart

end testcases.Aggregate

import External.one_for_all.output_cases_generated.Components

namespace testcases.Aggregate
open Tamarin.Semantics GroundExecution

abbrev V := Value sourceTheory.sig
abbrev triple (m k nr : M) := pair m (pair (pk k) nr)

def Only (tr : Trace FV PV E) (aggregate payload result : M) : Prop :=
  ∀ (xs : List Q) (t : Rat), observed tr "VerifyAgg" xs t → xs = [cls aggregate, cls payload, cls result]

theorem fields {a b c d e f : Q} (h : [a,b,c] = [d,e,f]) : a = d ∧ b = e ∧ c = f := by
  simpa only [List.cons.injEq, and_true] using h

theorem unaryCong (f : String) {x y : M} (h : cls x = cls y) : cls (.app f [x]) = cls (.app f [y]) :=
  Msg.cls_eq_iff.mpr (EqE.cong f [] [] (Msg.cls_eq_iff.mp h))

theorem singleTrue {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    (si m k number : V) (only : Only tr (agg (pair si.term number.term)) (triple m.term k.term number.term) truth)
    (secure : (∀ t, ¬ observed tr "RegisterHonestKey" [cls (pk k.term)] t) ∨ cls (sign m.term k.term) = cls si.term)
    (apart : Models sourceTheory.sig tr testcases.NotEqual.deep) : sourceTheory.IsAdmissibleTrace tr := by
  have noSig (a b : M) (y z : Q) (t : Rat) (h : observed tr "VerifyAgg" [cls (agg (union a b)),y,z] t) : False :=
    union_ne_pair _ _ _ _ (aggPart (fields (only _ t h)).1)
  have noMsg (x : Q) (a b : M) (z : Q) (t : Rat) (h : observed tr "VerifyAgg" [x,cls (union a b),z] t) : False :=
    union_ne_pair _ _ _ _ (fields (only _ t h)).2.1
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
  · intro θ _ _ _ _ _ _ _ _ _ _ _ _ _ t h
    exact (noSig _ _ _ _ t h).elim
  · intro θ _ _ _ _ _ _ _ _ _ t u h
    exact Msg.cls_eq_iff.mp ((fields (only _ t h.1)).2.2.trans (fields (only _ u h.2)).2.2.symm)
  · intro θ _ _ _ _ _ _ _ _ _ _ _ t h
    exact (noMsg _ _ _ _ t h).elim
  · intro θ _ _ _ _ _ _ _ _ _ t h
    exact (noSig _ _ _ _ t h).elim
  · intro θ _ s _ x _ key _ nr _ t h
    have result := fields (only _ t h)
    have hs := (pairParts (aggPart result.1)).1
    have parts := pairParts result.2.1
    have hpk := (pairParts parts.2).1
    have hk := pkPart hpk
    rcases secure with unregistered | signed
    · left
      rintro ⟨u, reg⟩
      change observed tr "RegisterHonestKey" [cls (pk key)] u at reg
      exact unregistered u (hpk ▸ reg)
    · apply Or.inr
      apply Msg.cls_eq_iff.mp
      have rebuilt : cls (sign x key) = cls (sign m.term k.term) :=
        Msg.cls_eq_iff.mpr ((EqE.cong "sign" [] [key] (Msg.cls_eq_iff.mp parts.1)).trans
          (EqE.cong "sign" [m.term] [] (Msg.cls_eq_iff.mp hk)))
      exact rebuilt.trans (signed.trans hs.symm)
  · intro θ _ aggregate _ x _ key _ nr _ t h
    have data := fields (only _ t h)
    have num := (pairParts (pairParts data.2.1).2).2
    refine ⟨si.term, si.built, ?_⟩
    change observed tr "VerifyAgg" [cls (agg (pair si.term nr)), cls (triple x key nr), cls truth] t
    change observed tr "VerifyAgg" [cls aggregate, cls (triple x key nr), cls truth] t at h
    have sameNumber : cls nr = cls number.term := num
    have aggEq : cls (agg (pair si.term nr)) = cls aggregate :=
      (unaryCong "agg" (pairClassCong rfl sameNumber)).trans data.1.symm
    rwa [aggEq]
  · intro θ _ s _ nr _ payload _ t h
    have data := fields (only _ t h)
    have num := (pairParts (aggPart data.1)).2
    refine ⟨m.term, m.built, k.term, k.built, Msg.cls_eq_iff.mp ?_⟩
    exact data.2.1.trans (pairClassCong rfl (pairClassCong rfl num.symm))
  · intro θ _
    rintro ⟨_, _, _, _, _, _, _, _, _, _, t, h⟩
    exact noSig _ _ _ _ t h
  · intro θ _
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, t, h⟩
    exact noMsg _ _ _ _ t h
  · intro θ _
    rintro ⟨_, _, _, _, _, _, _, _, t, h⟩
    exact noSig _ _ _ _ t h
  · intro θ _
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, t, h⟩
    exact noMsg _ _ _ _ t h
  · exact apart

end testcases.Aggregate

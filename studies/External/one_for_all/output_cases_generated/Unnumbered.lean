import External.one_for_all.output_cases_generated.Singleton

namespace testcases.Aggregate
open Tamarin.Semantics GroundExecution BagObservation

def rootView : View Q → String
  | .atom => ""
  | .bag _ => "union"
  | .node f _ => f.text

noncomputable def root (m : M) := rootView ((model FV PV E).eval m).2
theorem root_congr {a b : M} (h : cls a = cls b) : root a = root b :=
  congrArg (fun q => rootView ((model FV PV E).onClass observationOK q).2) h

/-- Without a number field, neither the singleton nor the multiset premise of
the source's signature-verification restrictions can match the record. -/
theorem unnumberedTrue {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    (s m k : M) (only : Only tr (agg s) (pair m (pk k)) truth) (notBag : root s ≠ "union") (notPair : root s ≠ "pair")
    (apart : Models sourceTheory.sig tr testcases.NotEqual.deep) : sourceTheory.IsAdmissibleTrace tr := by
  have noSig (a b : M) (y z : Q) (t : Rat) (h : observed tr "VerifyAgg" [cls (agg (union a b)),y,z] t) : False :=
    notBag (root_congr (aggPart (fields (only _ t h)).1).symm)
  have noPair (a b : M) (y z : Q) (t : Rat) (h : observed tr "VerifyAgg" [cls (agg (pair a b)),y,z] t) : False :=
    notPair (root_congr (aggPart (fields (only _ t h)).1).symm)
  have noMsg (x : Q) (a b : M) (z : Q) (t : Rat) (h : observed tr "VerifyAgg" [x,cls (union a b),z] t) : False :=
    union_ne_pair _ _ _ _ (fields (only _ t h)).2.1
  have noTriple (x : Q) (a b n : M) (z : Q) (t : Rat) (h : observed tr "VerifyAgg" [x,cls (triple a b n),z] t) : False := by
    have wrong := root_congr (pairParts (fields (only _ t h)).2.1).2
    exact (by decide : "pair" ≠ "pk") wrong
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
  · intro θ _ _ _ _ _ _ _ _ _ t h
    exact (noPair _ _ _ _ t h).elim
  · intro θ _ _ _ _ _ _ _ _ _ t h
    exact (noTriple _ _ _ _ _ t h).elim
  · intro θ _ _ _ _ _ _ _ t h
    exact (noPair _ _ _ _ t h).elim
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

import External.one_for_all.output_cases_generated.Trace
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundAC

namespace testcases.Aggregate
open Tamarin.Semantics GroundExecution

abbrev sourceTheory := testcases.deep
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
abbrev E := sourceTheory.sig.equations
abbrev truth : Message := .app "true" []
abbrev falsity : Message := .app "false" []
def observed (tr : Trace FV PV E) (name : String) (xs : List (MsgE FV PV E)) (q : Rat) :=
  tr.actionOccursAt ⟨name,false,xs⟩ q

theorem true_ne_false : cls truth ≠ cls falsity := distinctMessages _ _ (by decide +kernel)

def rep : Representatives E :=
  (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 16 GroundAC.ordered).representatives

theorem falseTrace {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    (onlyFalse : ∀ x y z t, observed tr "VerifyAgg" [x,y,z] t → z = cls falsity)
    (correct : Models sourceTheory.sig tr testcases.Verification_Correctness_morePrecise.deep)
    (apart : Models sourceTheory.sig tr testcases.NotEqual.deep) : sourceTheory.IsAdmissibleTrace tr := by
  refine ⟨valid, ?_⟩
  intro r hr
  change r ∈ [testcases.Verification_Correctness_morePrecise.deep, testcases.Verification_Secure.deep, testcases.Consistency.deep, testcases.OneSignaturePerMessageKeyPair.deep, testcases.OneMessageKeyPairPerSignature.deep, testcases.Verification_Secure_OneSignature.deep, testcases.OneSignaturePerMessageKeyPair_OneSignature.deep, testcases.OneMessageKeyPairPerSignature_OneSignature.deep, testcases.NumbersSignatureUnique.deep, testcases.NumbersMessageUnique.deep, testcases.NumbersSignatureUnique_TwoSignatures.deep, testcases.NumbersMessageUnique_TwoSignatures.deep, testcases.NotEqual.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct
  · intro θ _
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ seen
    exact (true_ne_false (onlyFalse _ _ _ _ seen)).elim
  · intro θ _
    intro agg _ payload _ x _ y _ t u both
    exact Msg.cls_eq_iff.mp ((onlyFalse _ _ _ _ both.1).trans (onlyFalse _ _ _ _ both.2).symm)
  · intro θ _
    intro _ _ _ _ _ _ _ _ _ _ _ seen
    exact (true_ne_false (onlyFalse _ _ _ _ seen)).elim
  · intro θ _
    intro _ _ _ _ _ _ _ _ _ seen
    exact (true_ne_false (onlyFalse _ _ _ _ seen)).elim
  · intro θ _
    intro _ _ _ _ _ _ _ _ _ seen
    exact (true_ne_false (onlyFalse _ _ _ _ seen)).elim
  · intro θ _
    intro _ _ _ _ _ _ _ _ _ seen
    exact (true_ne_false (onlyFalse _ _ _ _ seen)).elim
  · intro θ _
    intro _ _ _ _ _ _ _ seen
    exact (true_ne_false (onlyFalse _ _ _ _ seen)).elim
  · intro θ _
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, seen⟩
    exact (true_ne_false (onlyFalse _ _ _ _ seen)).elim
  · intro θ _
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, seen⟩
    exact (true_ne_false (onlyFalse _ _ _ _ seen)).elim
  · intro θ _
    rintro ⟨_, _, _, _, _, _, _, _, _, seen⟩
    exact (true_ne_false (onlyFalse _ _ _ _ seen)).elim
  · intro θ _
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, seen⟩
    exact (true_ne_false (onlyFalse _ _ _ _ seen)).elim
  · exact apart

end testcases.Aggregate

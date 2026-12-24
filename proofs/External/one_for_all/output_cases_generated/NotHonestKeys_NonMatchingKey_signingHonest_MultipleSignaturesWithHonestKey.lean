import External.one_for_all.output_cases_generated.Multiple
import TamarinDyLean.ProtocolProofs.GroundSeparation

namespace testcases.NotHonestKeys_NonMatchingKey_signingHonest_MultipleSignaturesWithHonestKey
open Tamarin.Semantics GroundExecution testcases Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def m0 : Value sourceTheory.sig := .fresh 0
private def m1 : Value sourceTheory.sig := .fresh 5
private def m2 : Value sourceTheory.sig := .fresh 11
private def m3 : Value sourceTheory.sig := .app "sign" [m2, m1] (by decide)
private def m4 : Value sourceTheory.sig := .fresh 12
private def m5 : Value sourceTheory.sig := .pub "1"
private def m6 : Value sourceTheory.sig := .fresh 10
private def m7 : Value sourceTheory.sig := .app "sign" [m6, m0] (by decide)
private def m8 : Value sourceTheory.sig := .pub "2"
private def m9 : Value sourceTheory.sig := .app "pair" [m7, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m11 : Value sourceTheory.sig := .app "pair" [m10, m8] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m6, m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m3, m5] (by decide)
private def m14 : Value sourceTheory.sig := .app "pk" [m4] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m14, m5] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m2, m15] (by decide)

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 0)],
        publicNames := [("A", "$A")] },
    fresh sourceTheory 5,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 5)],
        publicNames := [("A", "$A")] },
    fresh sourceTheory 10,
    fresh sourceTheory 11,
    fresh sourceTheory 12,
    -- NotHonestKeys_NonMatchingKey_signingHonest_MultipleSignaturesWithHonestKey
    GroundBindings.protocolStep sourceTheory 75 (by decide) {
        fresh := [("m1", 11), ("m2", 10), ("skb", 12)],
        messages := [("sk2", m0), ("ska", m1)],
        publicNames := [("A", "$A")] } ]

private def e0 : Entry := ⟨m3, m2, m4, m5, m9, m12⟩
private def e1 : Entry := ⟨m7, m6, m0, m8, m13, m16⟩
private def entries : List Entry := [e0, e1]

private theorem single : singleRow rep witness "VerifyAgg" 8 [agg (table .sig entries), table .msg entries, truth] = true := by decide +kernel

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  apply multiTrue (es := entries)
  · exact scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel)
  · decide
  · decide +kernel
  · exact fun _ _ h => (singleRow_of_occurs single h).2
  · intro e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> apply equalRepresentative <;> decide +kernel
  · intro e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> apply equalRepresentative <;> decide +kernel
  · intro e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · left
      intro u registered
      have image := image_of_occurs (EquationModel.pairing FV PV) aggregateRespects registered
      exact (show [(EquationModel.pairing FV PV).eval m14.term] ∉ images (EquationModel.pairing FV PV) witness "RegisterHonestKey" by decide +kernel) image
    · exact Or.inr rfl
  · intro θ _ x _ y _ u seen
    exact unequal_arguments (EquationModel.pairing FV PV) aggregateRespects
      («as» := witness) (name := "NotEqual") (by decide +kernel) seen

theorem proof : testcases.NotHonestKeys_NonMatchingKey_signingHonest_MultipleSignaturesWithHonestKey := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨8,
    ⟨8, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩⟩

#tamarin_check_axioms proof

end testcases.NotHonestKeys_NonMatchingKey_signingHonest_MultipleSignaturesWithHonestKey

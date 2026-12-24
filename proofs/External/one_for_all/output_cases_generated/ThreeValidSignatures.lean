import External.one_for_all.output_cases_generated.Multiple
import TamarinDyLean.ProtocolProofs.GroundSeparation

namespace testcases.ThreeValidSignatures
open Tamarin.Semantics GroundExecution testcases Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def m0 : Value sourceTheory.sig := .fresh 15
private def m1 : Value sourceTheory.sig := .fresh 0
private def m2 : Value sourceTheory.sig := .app "sign" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .pub "1"
private def m4 : Value sourceTheory.sig := .fresh 16
private def m5 : Value sourceTheory.sig := .fresh 5
private def m6 : Value sourceTheory.sig := .app "sign" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .pub "2"
private def m8 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 17
private def m10 : Value sourceTheory.sig := .fresh 10
private def m11 : Value sourceTheory.sig := .app "sign" [m9, m10] (by decide)
private def m12 : Value sourceTheory.sig := .pub "3"
private def m13 : Value sourceTheory.sig := .app "pair" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "union" [m8, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pk" [m5] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m15, m7] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m4, m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "pk" [m10] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m18, m12] (by decide)
private def m20 : Value sourceTheory.sig := .app "pair" [m9, m19] (by decide)
private def m21 : Value sourceTheory.sig := .app "union" [m17, m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m23 : Value sourceTheory.sig := .app "union" [m22, m13] (by decide)
private def m24 : Value sourceTheory.sig := .app "pk" [m1] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m24, m3] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m0, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "union" [m26, m20] (by decide)
private def m28 : Value sourceTheory.sig := .app "union" [m22, m8] (by decide)
private def m29 : Value sourceTheory.sig := .app "union" [m26, m17] (by decide)

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 0)],
        publicNames := [("A", "$A1")] },
    fresh sourceTheory 5,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 5)],
        publicNames := [("A", "$A2")] },
    fresh sourceTheory 10,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 10)],
        publicNames := [("A", "$A3")] },
    fresh sourceTheory 15,
    fresh sourceTheory 16,
    fresh sourceTheory 17,
    -- ThreeValidSignatures
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("m1", 15), ("m2", 16), ("m3", 17), ("sk1", 0), ("sk2", 5), ("sk3", 10)],
        publicNames := [("A1", "$A1"), ("A2", "$A2"), ("A3", "$A3")] } ]

private def e0 : Entry := ⟨m2, m0, m1, m3, m14, m21⟩
private def e1 : Entry := ⟨m6, m4, m5, m7, m23, m27⟩
private def e2 : Entry := ⟨m11, m9, m10, m12, m28, m29⟩
private def entries : List Entry := [e0, e1, e2]

private theorem single : singleRow rep witness "VerifyAgg" 10 [agg (table .sig entries), table .msg entries, truth] = true := by decide +kernel

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  apply multiTrue (es := entries)
  · exact scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel)
  · decide
  · decide +kernel
  · exact fun _ _ h => (singleRow_of_occurs single h).2
  · intro e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> apply equalRepresentative <;> decide +kernel
  · intro e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> apply equalRepresentative <;> decide +kernel
  · intro e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · intro θ _ x _ y _ u seen
    exact unequal_arguments (EquationModel.pairing FV PV) aggregateRespects
      («as» := witness) (name := "NotEqual") (by decide +kernel) seen

theorem proof : testcases.ThreeValidSignatures := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨10,
    ⟨10, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩⟩

#tamarin_check_axioms proof

end testcases.ThreeValidSignatures

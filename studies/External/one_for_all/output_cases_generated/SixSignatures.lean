import External.one_for_all.output_cases_generated.Multiple
import TamarinDyLean.ProtocolProofs.GroundSeparation

namespace testcases.SixSignatures
open Tamarin.Semantics GroundExecution testcases Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def m0 : Value sourceTheory.sig := .fresh 30
private def m1 : Value sourceTheory.sig := .fresh 0
private def m2 : Value sourceTheory.sig := .app "sign" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .pub "1"
private def m4 : Value sourceTheory.sig := .fresh 31
private def m5 : Value sourceTheory.sig := .fresh 5
private def m6 : Value sourceTheory.sig := .app "sign" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .pub "2"
private def m8 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 32
private def m10 : Value sourceTheory.sig := .fresh 10
private def m11 : Value sourceTheory.sig := .app "sign" [m9, m10] (by decide)
private def m12 : Value sourceTheory.sig := .pub "3"
private def m13 : Value sourceTheory.sig := .app "pair" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .fresh 33
private def m15 : Value sourceTheory.sig := .fresh 15
private def m16 : Value sourceTheory.sig := .app "sign" [m14, m15] (by decide)
private def m17 : Value sourceTheory.sig := .pub "4"
private def m18 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m19 : Value sourceTheory.sig := .fresh 34
private def m20 : Value sourceTheory.sig := .fresh 20
private def m21 : Value sourceTheory.sig := .app "sign" [m19, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "5"
private def m23 : Value sourceTheory.sig := .app "pair" [m21, m22] (by decide)
private def m24 : Value sourceTheory.sig := .fresh 35
private def m25 : Value sourceTheory.sig := .fresh 25
private def m26 : Value sourceTheory.sig := .app "sign" [m24, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "6"
private def m28 : Value sourceTheory.sig := .app "pair" [m26, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "union" [m23, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "union" [m18, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "union" [m13, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "union" [m8, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pk" [m5] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m33, m7] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m4, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pk" [m10] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m36, m12] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m9, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pk" [m15] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m39, m17] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m14, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pk" [m20] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m42, m22] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m19, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "pk" [m25] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m45, m27] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m24, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "union" [m44, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "union" [m41, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "union" [m38, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "union" [m35, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m53 : Value sourceTheory.sig := .app "union" [m52, m31] (by decide)
private def m54 : Value sourceTheory.sig := .app "pk" [m1] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m54, m3] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m0, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "union" [m56, m50] (by decide)
private def m58 : Value sourceTheory.sig := .app "union" [m8, m30] (by decide)
private def m59 : Value sourceTheory.sig := .app "union" [m52, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "union" [m35, m49] (by decide)
private def m61 : Value sourceTheory.sig := .app "union" [m56, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "union" [m13, m29] (by decide)
private def m63 : Value sourceTheory.sig := .app "union" [m8, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "union" [m52, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "union" [m38, m48] (by decide)
private def m66 : Value sourceTheory.sig := .app "union" [m35, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "union" [m56, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "union" [m18, m28] (by decide)
private def m69 : Value sourceTheory.sig := .app "union" [m13, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "union" [m8, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "union" [m52, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "union" [m41, m47] (by decide)
private def m73 : Value sourceTheory.sig := .app "union" [m38, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "union" [m35, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "union" [m56, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "union" [m18, m23] (by decide)
private def m77 : Value sourceTheory.sig := .app "union" [m13, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "union" [m8, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "union" [m52, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "union" [m41, m44] (by decide)
private def m81 : Value sourceTheory.sig := .app "union" [m38, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "union" [m35, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "union" [m56, m82] (by decide)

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
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 15)],
        publicNames := [("A", "$A4")] },
    fresh sourceTheory 20,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 20)],
        publicNames := [("A", "$A5")] },
    fresh sourceTheory 25,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 25)],
        publicNames := [("A", "$A6")] },
    fresh sourceTheory 30,
    fresh sourceTheory 31,
    fresh sourceTheory 32,
    fresh sourceTheory 33,
    fresh sourceTheory 34,
    fresh sourceTheory 35,
    -- SixSignatures
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("m1", 30), ("m2", 31), ("m3", 32), ("m4", 33), ("m5", 34), ("m6", 35), ("sk1", 0), ("sk2", 5), ("sk3", 10), ("sk4", 15), ("sk5", 20), ("sk6", 25)],
        publicNames := [("A1", "$A1"), ("A2", "$A2"), ("A3", "$A3"), ("A4", "$A4"), ("A5", "$A5"), ("A6", "$A6")] } ]

private def e0 : Entry := ⟨m2, m0, m1, m3, m32, m51⟩
private def e1 : Entry := ⟨m6, m4, m5, m7, m53, m57⟩
private def e2 : Entry := ⟨m11, m9, m10, m12, m59, m61⟩
private def e3 : Entry := ⟨m16, m14, m15, m17, m64, m67⟩
private def e4 : Entry := ⟨m21, m19, m20, m22, m71, m75⟩
private def e5 : Entry := ⟨m26, m24, m25, m27, m79, m83⟩
private def entries : List Entry := [e0, e1, e2, e3, e4, e5]

private theorem single : singleRow rep witness "VerifyAgg" 19 [agg (table .sig entries), table .msg entries, truth] = true := by decide +kernel

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  apply multiTrue (es := entries)
  · exact scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel)
  · decide
  · decide +kernel
  · exact fun _ _ h => (singleRow_of_occurs single h).2
  · intro e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> apply equalRepresentative <;> decide +kernel
  · intro e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> apply equalRepresentative <;> decide +kernel
  · intro e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · intro θ _ x _ y _ u seen
    exact unequal_arguments (EquationModel.pairing FV PV) aggregateRespects
      («as» := witness) (name := "NotEqual") (by decide +kernel) seen

theorem proof : testcases.SixSignatures := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨19,
    ⟨19, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩⟩

#tamarin_check_axioms proof

end testcases.SixSignatures

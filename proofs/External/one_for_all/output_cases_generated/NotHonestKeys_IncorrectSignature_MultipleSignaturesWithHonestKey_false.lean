import External.one_for_all.output_cases_generated.Aggregate
import TamarinDyLean.ProtocolProofs.GroundSeparation

namespace testcases.NotHonestKeys_IncorrectSignature_MultipleSignaturesWithHonestKey_false
open Tamarin.Semantics GroundExecution testcases Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def m0 : Value sourceTheory.sig := .fresh 0
private def m1 : Value sourceTheory.sig := .fresh 5
private def m2 : Value sourceTheory.sig := .app "sign" [m1, m0] (by decide)
private def m3 : Value sourceTheory.sig := .pub "2"
private def m4 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value sourceTheory.sig := .fresh 8
private def m6 : Value sourceTheory.sig := .pub "1"
private def m7 : Value sourceTheory.sig := .app "pair" [m5, m6] (by decide)
private def m8 : Value sourceTheory.sig := .app "union" [m4, m7] (by decide)
private def m9 : Value sourceTheory.sig := .app "agg" [m8] (by decide)
private def m10 : Value sourceTheory.sig := .fresh 6
private def m11 : Value sourceTheory.sig := .fresh 7
private def m12 : Value sourceTheory.sig := .app "pk" [m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m12, m6] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m10, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m15, m3] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m1, m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "union" [m14, m17] (by decide)
private def m19 : Value sourceTheory.sig := .app "false" [] (by decide)
private def m20 : Value sourceTheory.sig := .app "union" [m7, m4] (by decide)
private def m21 : Value sourceTheory.sig := .app "agg" [m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "sign" [m10, m11] (by decide)

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 0)],
        publicNames := [("A", "$A")] },
    fresh sourceTheory 5,
    fresh sourceTheory 6,
    fresh sourceTheory 7,
    fresh sourceTheory 8,
    -- NotHonestKeys_IncorrectSignature_MultipleSignaturesWithHonestKey_false
    GroundBindings.protocolStep sourceTheory 83 (by decide) {
        fresh := [("m1", 6), ("m2", 5), ("sig", 8), ("sk1", 7)],
        messages := [("sk2", m0)],
        publicNames := [("A", "$A")] } ]

private theorem single : singleRow rep witness "VerifyAgg" 7 [m9.term, m18.term, m19.term] = true := by decide +kernel

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  apply falseTrace
  · exact scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel)
  · intro x y z u seen
    obtain ⟨_, args⟩ := singleRow_of_occurs single seen
    exact (List.cons.inj (List.cons.inj (List.cons.inj args).2).2).1
  · intro θ _ agg _ messages _ u seen
    obtain ⟨rfl, _⟩ := singleRow_of_occurs single seen
    apply Or.inl
    refine ⟨m5.term, m5.built, m6.term, m6.built, m4.term, m4.built, m10.term, m10.built, m11.term, m11.built, m17.term, m17.built, ?_, ?_⟩
    · exact hasAction_sound (i := 6) (rep := rep) (as := witness) (name := "VerifyAgg")
        (args := [m21.term, m18.term, m19.term]) (by decide +kernel)
    · exact Or.inl (fun eq => distinctMessages m5.term m22.term (by decide +kernel) (Msg.cls_eq_iff.mpr eq))
  · intro θ _ x _ y _ u seen
    exact unequal_arguments (EquationModel.pairing FV PV) aggregateRespects
      (as := witness) (name := "NotEqual") (by decide +kernel) seen

theorem proof : testcases.NotHonestKeys_IncorrectSignature_MultipleSignaturesWithHonestKey_false := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨7,
    ⟨7, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩⟩

#tamarin_check_axioms proof

end testcases.NotHonestKeys_IncorrectSignature_MultipleSignaturesWithHonestKey_false

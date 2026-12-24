import External.one_for_all.output_cases_generated.Aggregate
import TamarinDyLean.ProtocolProofs.GroundSeparation

namespace testcases.NoSignature_false
open Tamarin.Semantics GroundExecution testcases Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def m0 : Value sourceTheory.sig := .fresh 6
private def m1 : Value sourceTheory.sig := .pub "1"
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .app "agg" [m2] (by decide)
private def m4 : Value sourceTheory.sig := .fresh 5
private def m5 : Value sourceTheory.sig := .fresh 0
private def m6 : Value sourceTheory.sig := .app "pk" [m5] (by decide)
private def m7 : Value sourceTheory.sig := .app "pair" [m6, m1] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m4, m7] (by decide)
private def m9 : Value sourceTheory.sig := .app "false" [] (by decide)
private def m10 : Value sourceTheory.sig := .app "sign" [m4, m5] (by decide)

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 0)],
        publicNames := [("A", "$A")] },
    fresh sourceTheory 5,
    fresh sourceTheory 6,
    -- NoSignature_false
    GroundBindings.protocolStep sourceTheory 30 (by decide) {
        fresh := [("m", 5), ("s", 6), ("sk", 0)],
        publicNames := [("A", "$A")] } ]

private theorem single : singleRow rep witness "VerifyAgg" 5 [m3.term, m8.term, m9.term] = true := by decide +kernel

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  apply falseTrace
  · exact scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel)
  · intro x y z u seen
    obtain ⟨_, args⟩ := singleRow_of_occurs single seen
    exact (List.cons.inj (List.cons.inj (List.cons.inj args).2).2).1
  · intro θ _ agg _ messages _ u seen
    obtain ⟨rfl, _⟩ := singleRow_of_occurs single seen
    apply Or.inr
    refine ⟨m0.term, m0.built, m1.term, m1.built, m4.term, m4.built, m5.term, m5.built, ?_, ?_⟩
    · exact hasAction_sound (i := 4) (rep := rep) (as := witness) (name := "VerifyAgg")
        (args := [m3.term, m8.term, m9.term]) (by decide +kernel)
    · exact Or.inl (fun eq => distinctMessages m0.term m10.term (by decide +kernel) (Msg.cls_eq_iff.mpr eq))
  · intro θ _ x _ y _ u seen
    exact unequal_arguments (EquationModel.pairing FV PV) aggregateRespects
      (as := witness) (name := "NotEqual") (by decide +kernel) seen

theorem proof : testcases.NoSignature_false := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨5,
    ⟨5, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩⟩

#tamarin_check_axioms proof

end testcases.NoSignature_false

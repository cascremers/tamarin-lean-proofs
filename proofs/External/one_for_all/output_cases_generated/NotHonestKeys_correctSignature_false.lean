import External.one_for_all.output_cases_generated.Aggregate
import TamarinDyLean.ProtocolProofs.GroundSeparation

namespace testcases.NotHonestKeys_correctSignature_false
open Tamarin.Semantics GroundExecution testcases Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def m0 : Value sourceTheory.sig := .fresh 0
private def m1 : Value sourceTheory.sig := .fresh 1
private def m2 : Value sourceTheory.sig := .app "sign" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .pub "1"
private def m4 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value sourceTheory.sig := .app "agg" [m4] (by decide)
private def m6 : Value sourceTheory.sig := .app "pk" [m1] (by decide)
private def m7 : Value sourceTheory.sig := .app "pair" [m6, m3] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m0, m7] (by decide)
private def m9 : Value sourceTheory.sig := .app "false" [] (by decide)

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    fresh sourceTheory 1,
    -- NotHonestKeys_correctSignature_false
    GroundBindings.protocolStep sourceTheory 78 (by decide) {
        fresh := [("m", 0), ("sk", 1)] } ]

private theorem single : singleRow rep witness "VerifyAgg" 3 [m5.term, m8.term, m9.term] = true := by decide +kernel

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  apply falseTrace
  · exact scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel)
  · intro x y z u seen
    obtain ⟨_, args⟩ := singleRow_of_occurs single seen
    exact (List.cons.inj (List.cons.inj (List.cons.inj args).2).2).1
  · intro θ _ agg _ messages _ u seen
    obtain ⟨rfl, _⟩ := singleRow_of_occurs single seen
    apply Or.inr
    refine ⟨m2.term, m2.built, m3.term, m3.built, m0.term, m0.built, m1.term, m1.built, ?_, ?_⟩
    · exact hasAction_sound (i := 2) (rep := rep) (as := witness) (name := "VerifyAgg")
        (args := [m5.term, m8.term, m9.term]) (by decide +kernel)
    · apply Or.inr
      rintro ⟨u, registered⟩
      have image := image_of_occurs (EquationModel.pairing FV PV) aggregateRespects registered
      exact (show [(EquationModel.pairing FV PV).eval m6.term] ∉ images (EquationModel.pairing FV PV) witness "RegisterHonestKey" by decide +kernel) image
  · intro θ _ x _ y _ u seen
    exact unequal_arguments (EquationModel.pairing FV PV) aggregateRespects
      (as := witness) (name := "NotEqual") (by decide +kernel) seen

theorem proof : testcases.NotHonestKeys_correctSignature_false := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨3,
    ⟨3, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩⟩

#tamarin_check_axioms proof

end testcases.NotHonestKeys_correctSignature_false

import External.one_for_all.output_cases_generated.Singleton
import TamarinDyLean.ProtocolProofs.GroundSeparation

namespace testcases.NotHonestKeys_correctSignature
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
private def m9 : Value sourceTheory.sig := .app "true" [] (by decide)

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    fresh sourceTheory 1,
    -- NotHonestKeys_correctSignature
    GroundBindings.protocolStep sourceTheory 66 (by decide) {
        fresh := [("m", 0), ("sk", 1)] } ]

private theorem single : singleRow rep witness "VerifyAgg" 3 [m5.term, m8.term, m9.term] = true := by decide +kernel

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  apply singleTrue (si := m2) (m := m0) (k := m1) (number := m3)
  · exact scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel)
  · exact fun _ _ h => (singleRow_of_occurs single h).2
  · exact Or.inr rfl
  · intro θ _ x _ y _ u seen
    exact unequal_arguments (EquationModel.pairing FV PV) aggregateRespects
      («as» := witness) (name := "NotEqual") (by decide +kernel) seen

theorem proof : testcases.NotHonestKeys_correctSignature := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨3,
    ⟨3, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩⟩

#tamarin_check_axioms proof

end testcases.NotHonestKeys_correctSignature

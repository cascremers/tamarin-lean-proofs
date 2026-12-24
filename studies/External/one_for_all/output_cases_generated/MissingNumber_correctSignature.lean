import External.one_for_all.output_cases_generated.Unnumbered
import TamarinDyLean.ProtocolProofs.GroundSeparation

namespace testcases.MissingNumber_correctSignature
open Tamarin.Semantics GroundExecution testcases Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def m0 : Value sourceTheory.sig := .fresh 5
private def m1 : Value sourceTheory.sig := .fresh 0
private def m2 : Value sourceTheory.sig := .app "sign" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .app "agg" [m2] (by decide)
private def m4 : Value sourceTheory.sig := .app "pk" [m1] (by decide)
private def m5 : Value sourceTheory.sig := .app "pair" [m0, m4] (by decide)
private def m6 : Value sourceTheory.sig := .app "true" [] (by decide)

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 0)],
        publicNames := [("A", "$A")] },
    fresh sourceTheory 5,
    -- MissingNumber_correctSignature
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("m", 5), ("sk", 0)],
        publicNames := [("A", "$A")] } ]

private theorem single : singleRow rep witness "VerifyAgg" 4 [m3.term, m5.term, m6.term] = true := by decide +kernel

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  apply unnumberedTrue (s := m2.term) (m := m0.term) (k := m1.term)
  · exact scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel)
  · exact fun _ _ h => (singleRow_of_occurs single h).2
  · decide +kernel
  · decide +kernel
  · intro θ _ x _ y _ u seen
    exact unequal_arguments (EquationModel.pairing FV PV) aggregateRespects
      («as» := witness) (name := "NotEqual") (by decide +kernel) seen

theorem proof : testcases.MissingNumber_correctSignature := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨4,
    ⟨4, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩⟩

#tamarin_check_axioms proof

end testcases.MissingNumber_correctSignature

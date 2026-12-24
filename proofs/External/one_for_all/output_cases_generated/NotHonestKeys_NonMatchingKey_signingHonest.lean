import External.one_for_all.output_cases_generated.Singleton
import TamarinDyLean.ProtocolProofs.GroundSeparation

namespace testcases.NotHonestKeys_NonMatchingKey_signingHonest
open Tamarin.Semantics GroundExecution testcases Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def m0 : Value sourceTheory.sig := .fresh 0
private def m1 : Value sourceTheory.sig := .fresh 5
private def m2 : Value sourceTheory.sig := .app "sign" [m1, m0] (by decide)
private def m3 : Value sourceTheory.sig := .pub "1"
private def m4 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value sourceTheory.sig := .app "agg" [m4] (by decide)
private def m6 : Value sourceTheory.sig := .fresh 6
private def m7 : Value sourceTheory.sig := .app "pk" [m6] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m7, m3] (by decide)
private def m9 : Value sourceTheory.sig := .app "pair" [m1, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "true" [] (by decide)

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- Register_pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltkA", 0)],
        publicNames := [("A", "$A")] },
    fresh sourceTheory 5,
    fresh sourceTheory 6,
    -- NotHonestKeys_NonMatchingKey_signingHonest
    GroundBindings.protocolStep sourceTheory 69 (by decide) {
        fresh := [("m", 5), ("sk2", 6)],
        messages := [("sk1", m0)],
        publicNames := [("A", "$A")] } ]

private theorem single : singleRow rep witness "VerifyAgg" 5 [m5.term, m9.term, m10.term] = true := by decide +kernel

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  apply singleTrue (si := m2) (m := m1) (k := m6) (number := m3)
  · exact scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel)
  · exact fun _ _ h => (singleRow_of_occurs single h).2
  · left
    intro u registered
    have image := image_of_occurs (EquationModel.pairing FV PV) aggregateRespects registered
    exact (show [(EquationModel.pairing FV PV).eval m7.term] ∉ images (EquationModel.pairing FV PV) witness "RegisterHonestKey" by decide +kernel) image
  · intro θ _ x _ y _ u seen
    exact unequal_arguments (EquationModel.pairing FV PV) aggregateRespects
      («as» := witness) (name := "NotEqual") (by decide +kernel) seen

theorem proof : testcases.NotHonestKeys_NonMatchingKey_signingHonest := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨5,
    ⟨5, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩⟩

#tamarin_check_axioms proof

end testcases.NotHonestKeys_NonMatchingKey_signingHonest

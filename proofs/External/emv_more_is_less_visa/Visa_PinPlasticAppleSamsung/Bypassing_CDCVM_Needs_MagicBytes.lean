import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Transit_Zero_NoAuth
import TamarinDyLean.ProtocolProofs.GroundExclusion

namespace Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MagicBytes
open Tamarin.Semantics GroundExecution Correctness_Samsung_NoAuthAiP_Transit_Zero_NoAuth
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem refutation : ¬ Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MagicBytes := by
  intro claim
  let b : GroundBindings Visa_PinPlasticAppleSamsung.deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have required := claim (actionsTrace witness) admissible θ b.sorted m55.term m55.built m30.term m30.built 53
    ⟨(hasAction_sound (i := 52) (rep := rep) («as» := witness) (name := "Bank_Accepts_Short") (args := [m55.term, m30.term]) (by decide +kernel)), fun ⟨_,bad⟩ => absent (steps := witness) (by rfl) bad⟩
  rcases required with ⟨_,seen⟩ | rest
  · exact absentArgs signatureOK rfl witness "CDCVM_Used" [m55.term, m30.term] (by decide +kernel) seen
  · obtain ⟨_,seen⟩ := rest
    exact absent (steps := witness) (by rfl) seen

#tamarin_check_axioms refutation
end Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MagicBytes

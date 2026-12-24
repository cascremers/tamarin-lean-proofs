import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Retail_High_Auth
import TamarinDyLean.ProtocolProofs.GroundExclusion

namespace Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MCC_Equal_Transit
open Tamarin.Semantics GroundExecution Correctness_Samsung_NoAuthAiP_Retail_High_Auth
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem refutation : ¬ Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MCC_Equal_Transit := by
  intro claim
  let b : GroundBindings Visa_PinPlasticAppleSamsung.deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have required := claim (actionsTrace witness) admissible θ b.sorted m67.term m67.built m15.term m15.built m68.term m68.built m29.term m29.built m27.term m27.built m46.term m46.built m54.term m54.built m53.term m53.built m59.term m59.built m44.term m44.built m39.term m39.built 50
    ⟨(hasAction_sound (i := 49) (rep := rep) («as» := witness) (name := "Bank_Accepts") (args := [m67.term, m15.term, m44.term, m39.term, m68.term, m29.term, m27.term, m46.term, m54.term, m53.term, m59.term]) (by decide +kernel)), fun ⟨_,bad⟩ => absent (steps := witness) (by rfl) bad⟩
  rcases required with ⟨_,seen⟩ | rest
  · exact absentArgs signatureOK rfl witness "CDCVM_Used" [m44.term, m29.term] (by decide +kernel) seen
  · exact distinctFreeMessages m39.term (.pub "transit".toUTF8) (by decide) (by decide) (by decide) (Quotient.sound rest)

#tamarin_check_axioms refutation
end Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MCC_Equal_Transit

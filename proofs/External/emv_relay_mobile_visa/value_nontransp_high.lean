import External.emv_relay_mobile_visa.ValueRun

namespace Mobile_Visa_EMV_with_MagicBytes.value_nontransp_high
open Tamarin.Semantics GroundExecution ValueRun

theorem proof : Mobile_Visa_EMV_with_MagicBytes.value_nontransp_high :=
  ⟨actionsTrace (witness .retailHigh),admissible .retailHigh,fun _ _ => finish .retailHigh⟩

#tamarin_check_axioms proof
end Mobile_Visa_EMV_with_MagicBytes.value_nontransp_high

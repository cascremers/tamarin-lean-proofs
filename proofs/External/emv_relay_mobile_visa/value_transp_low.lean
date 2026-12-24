import External.emv_relay_mobile_visa.ValueRun

namespace Mobile_Visa_EMV_with_MagicBytes.value_transp_low
open Tamarin.Semantics GroundExecution ValueRun

theorem proof : Mobile_Visa_EMV_with_MagicBytes.value_transp_low :=
  ⟨actionsTrace (witness .transitLow),admissible .transitLow,fun _ _ => finish .transitLow⟩

#tamarin_check_axioms proof
end Mobile_Visa_EMV_with_MagicBytes.value_transp_low

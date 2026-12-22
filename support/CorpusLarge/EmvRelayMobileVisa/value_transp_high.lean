import CorpusLarge.EmvRelayMobileVisa.ValueRun

namespace Mobile_Visa_EMV_with_MagicBytes.value_transp_high
open Tamarin.Semantics GroundExecution ValueRun

theorem proof : Mobile_Visa_EMV_with_MagicBytes.value_transp_high :=
  ⟨actionsTrace (witness .transitHigh),admissible .transitHigh,fun _ _ => finish .transitHigh⟩

#tamarin_check_axioms proof
end Mobile_Visa_EMV_with_MagicBytes.value_transp_high

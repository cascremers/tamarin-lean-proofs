import CorpusLarge.EmvRelayMobileVisa.ValueRun

namespace Mobile_Visa_EMV_with_MagicBytes.value_nontransp_low
open Tamarin.Semantics GroundExecution ValueRun

theorem proof : Mobile_Visa_EMV_with_MagicBytes.value_nontransp_low :=
  ⟨actionsTrace (witness .retailLow),admissible .retailLow,fun _ _ => finish .retailLow⟩

#tamarin_check_axioms proof
end Mobile_Visa_EMV_with_MagicBytes.value_nontransp_low

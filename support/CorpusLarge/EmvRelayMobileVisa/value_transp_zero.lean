import CorpusLarge.EmvRelayMobileVisa.ValueRun

namespace Mobile_Visa_EMV_with_MagicBytes.value_transp_zero
open Tamarin.Semantics GroundExecution ValueRun

theorem proof : Mobile_Visa_EMV_with_MagicBytes.value_transp_zero :=
  ⟨actionsTrace (witness .transitZero),admissible .transitZero,fun _ _ => finish .transitZero⟩

#tamarin_check_axioms proof
end Mobile_Visa_EMV_with_MagicBytes.value_transp_zero

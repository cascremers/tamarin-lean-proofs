import Distribution.Shared.SharedProofCommands

namespace WrapDecChecks
open Lean Elab Command

/-- The two manual exports share rules and restrictions but declare the
    same namespace in distinct modules. Recheck all proof terms in the
    environment containing the selected export. -/
elab "#wrap_dec_invariant" : command => do
  SharedProofCommands.check "WrapDecInvariant" (include_str "../../Distribution/examples/sapic/manual_proofs/encWrapDecUnwrap/Shared/WrapDecInvariant.lean")
  SharedProofCommands.check "WrapDecStore" (include_str "../../Distribution/examples/sapic/manual_proofs/encWrapDecUnwrap/Shared/WrapDecStore.lean")
  SharedProofCommands.check "WrapDecAlgebra" (include_str "../../Distribution/examples/sapic/manual_proofs/encWrapDecUnwrap/Shared/WrapDecAlgebra.lean")
  SharedProofCommands.check "WrapDecFlow" (include_str "../../Distribution/examples/sapic/manual_proofs/encWrapDecUnwrap/Shared/WrapDecFlow.lean")
  SharedProofCommands.check "WrapDecSteps" (include_str "../../Distribution/examples/sapic/manual_proofs/encWrapDecUnwrap/Shared/WrapDecSteps.lean")

end WrapDecChecks

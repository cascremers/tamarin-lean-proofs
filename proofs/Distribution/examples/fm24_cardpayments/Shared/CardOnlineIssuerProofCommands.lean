import Shared.Inputs.CardIssuerProofInputs
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.ExposureAlgebra
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.NamedInvariant

namespace CardOnlineIssuerProofCommands
open Lean Elab Command

/-- Each command rechecks the full rule and restriction indices of the selected model. -/
def check (name : String) : CommandElabM Unit := do
  for (file,source) in [("CardOnlineIssuerTerms.lean",CardIssuerProofInputs.terms),
      ("CardOnlineIssuerAuthorization.lean",CardIssuerProofInputs.authorization),
      ("CardOnlineIssuerFlow.lean",CardIssuerProofInputs.flow)] do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low.IssuerSafety" (name ++ ".IssuerSafety"))

end CardOnlineIssuerProofCommands

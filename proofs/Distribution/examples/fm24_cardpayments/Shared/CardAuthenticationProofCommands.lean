import Distribution.examples.fm24_cardpayments.Shared.CardAuthenticationProofInputs
import Shared.Inputs.CardIssuerProofInputs
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.AllocationSeparation
import TamarinDyLean.ProtocolProofs.ConstructorFields
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.NamedInvariant
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.LinearStages

namespace CardAuthenticationProofCommands
open Lean Elab Command

/-- Recheck the equations, secrecy analysis, channel history, and linear use
against the selected model's rules, actions, and restrictions. -/
def check (name : String) : CommandElabM Unit := do
  let base := [("CardOnlineIssuerTerms.lean",CardIssuerProofInputs.terms),
    ("CardOnlineIssuerAuthorization.lean",CardIssuerProofInputs.authorization)]
  for (file,source) in base ++ CardAuthenticationProofInputs.modules do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".CardReplay."))

end CardAuthenticationProofCommands

import ProofReuse.CardPayments.PIN
import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardOnlineIssuerProofCommands

namespace CardPINIssuerProofCommands
open Lean Elab Command

def check (name : String) : CommandElabM Unit := do
  CardOnlineIssuerProofCommands.check name
  SharedProofCommands.check "CardPINIssuerMode.lean"
    (CardPINProofInputs.mode.replace "C8_LocalAuth_CopyIAD_OnlinePIN_High.IssuerSafety" (name ++ ".IssuerSafety"))

end CardPINIssuerProofCommands

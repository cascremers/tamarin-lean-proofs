import Distribution.examples.fm24_cardpayments.Shared.CardLocalProofCommands

namespace CardLocalRelayProofCommands
open Lean Elab Command

def check (name : String) : CommandElabM Unit := do
  for (file,source) in [("CardRelayNonceOrder.lean",include_str "CardRelayNonceOrder.lean"),
      ("CardRelayState.lean",include_str "CardRelayState.lean"),("CardLocalRelay.lean",include_str "CardLocalRelay.lean")] do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".LocalPayment."))

end CardLocalRelayProofCommands

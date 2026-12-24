import ProofReuse.CardPayments.LocalCommands

namespace CardLocalRelayProofCommands
open Lean Elab Command

def check (name : String) : CommandElabM Unit := do
  for (file,source) in [("CardRelayNonceOrder.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Relay/CardRelayNonceOrder.lean"),
      ("CardRelayState.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Relay/CardRelayState.lean"),("CardLocalRelay.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Relay/CardLocalRelay.lean")] do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".LocalPayment."))

end CardLocalRelayProofCommands

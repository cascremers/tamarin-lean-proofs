import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardTerminalAgreement
import Distribution.examples.fm24_cardpayments.Shared.Relay.CardRelayState

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem receiptForTerminal {ex i σ} (valid : Valid ex) (terminal : Fire ex i R[32] σ) :
    ∃ j τ, Fire ex j R[26] τ ∧ cls (terminalTx τ) = cls (acceptTx σ) ∧ cls (V τ "UN") = cls (V σ "UN") ∧
      cls (V τ "DRRE") = cls (V σ "DRRE") ∧ Ended ex (cls (V σ "UN")) (cls (V σ "DRRE")) := by
  have receipt := Execution.Fired.premise_invariant valid (relayTracked ex) (fun f => relayStep f) terminal R[32].premises[0] (.head _)
    (by first | exact (by decide +kernel : "Terminal_Requested_Online_Authz_C8" ∈ relayStates)
              | exact (by decide +kernel : "Terminal_Sent_Transaction_to_Issuer_C8" ∈ relayStates))
  have cp (p d v x n a h id : M) : copied (cls (txn p (tuple d (lit "CopyIAD")) v x n a h id)) := by
    simp only [copied,txAip,txnClass,transaction,tuple,binClass,firstPair,restPair]
  have un : challenge (cls (R[32].premises[0].args[3].inst σ)) = cls (V σ "UN") := challengeOf ..
  exact un ▸ receipt (cp ..)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

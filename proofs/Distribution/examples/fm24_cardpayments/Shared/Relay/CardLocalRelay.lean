import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardLocalPayment
import Distribution.examples.fm24_cardpayments.Shared.Relay.CardRelayState

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem terminalEnds {ex i σ} (valid : Valid ex) (copy : Bool) (received : Fire ex i (responseRule copy) σ) :
    Ended ex (cls (V σ "UN")) (cls (V σ "DRRE")) := by
  cases copy
  · have h := relayEndAt valid received R[27].premises[0] (.head _) rfl
    change Ended ex (challenge (cls (terminalX σ))) _ at h
    exact (terminalNonce σ) ▸ h
  · have h := relayEndAt valid received R[26].premises[0] (.head _) rfl
    change Ended ex (challenge (cls (terminalX σ))) _ at h
    exact (terminalNonce σ) ▸ h

private theorem cardActed {ex i σ} (valid : Valid ex) (copy : Bool) (sent : Fire ex i (cardRule copy) σ) :
    Acted ex (cls (F σ "PAN")) (cls (V σ "TRRE")) (cls (V σ "DRRE")) := by
  cases copy
  · exact actionForPlainCard valid sent
  · exact actionForCard valid sent

theorem paymentPhases {ex i term bank tx un dr} (valid : Valid ex) (p : Payment ex i term bank tx un dr) :
    FastPhases ex (first tx) un dr := by
  have act := cardActed valid p.copy p.sent
  have ends := terminalEnds valid p.copy p.received
  have pan : first tx = cls (F p.terminal "PAN") := by
    refine (congrArg first p.terminalTxEq.symm).trans ?_
    simp only [terminalTransaction,txnClass,transaction,firstPair]
  rw [p.authenticated.pan,← pan,p.authenticated.challenge,p.authenticated.response,p.terminalUN,p.terminalDR] at act
  rw [p.terminalUN,p.terminalDR] at ends
  exact orderedPhases valid ends act

private theorem profile (p mode cvm x n ac iad aid : M) :
    let t := cls (txn p (tuple (lit "LocalAuth") mode) cvm x n ac iad aid)
    first (txAip t) = cls (lit "LocalAuth") ∧ first t = cls p := by
  simp only [txnClass,txAip,transaction,firstPair,restPair,tuple,binClass,and_self]

theorem localRelayPhases {ex u pan un dr} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (check : ex.trace.actionOccursAt (row "CheckRelayResistance" [pan,un,dr]) u) :
    FastPhases ex pan un dr ∨ LocalException ex u := by
  obtain ⟨ep,found,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid check
  first | change ep ∈ [(R[32],R[32].actions[1]),(allRules[33],allRules[33].actions[1])] at found
        | change ep ∈ [(R[32],R[32].actions[1])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  repeat' first | (rcases found with rfl | found) | subst found
  all_goals
    have config : first (txAip (cls (finalTx σ))) = cls (lit "LocalAuth") ∧ first (cls (finalTx σ)) = cls (F σ "PAN") := profile ..
    rcases finalPayment valid adm θ sorts fire (by first | exact .head _ | exact .tail _ (.head _)) config.1 config.2 with accepted | leaked
    · obtain ⟨pay⟩ := accepted
      have phases := paymentPhases valid pay
      have p : cls (F σ "PAN") = pan := Option.some.inj (factColumn same 0)
      have c : cls (V σ "UN") = un := Option.some.inj (factColumn same 1)
      have d : cls (V σ "DRRE") = dr := Option.some.inj (factColumn same 2)
      rw [config.2,p,c,d] at phases
      exact Or.inl phases
    · exact Or.inr leaked

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

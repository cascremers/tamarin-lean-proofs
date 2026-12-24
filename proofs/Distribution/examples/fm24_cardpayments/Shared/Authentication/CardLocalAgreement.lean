import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardLocalTerminalOrigin

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem localTxnProfile (p mode cvm x n ac iad aid : M) :
    let t := cls (txn p (tuple (lit "LocalAuth") mode) cvm x n ac iad aid)
    first (txAip t) = cls (lit "LocalAuth") ∧ first t = cls p := by
  simp only [txnClass,txAip,transaction,firstPair,restPair,tuple,binClass,and_self]

private theorem rawCardRun {ex i σ} (valid : Valid ex) (copy : Bool) (sent : Fire ex i (cardRule copy) σ) :
    ex.trace.actionOccursAt (row "Running" [cls (F σ "PAN"),cls (lit "Terminal"),tags "Card" "Terminal" (cls (cardTransaction copy σ))]) (tick i) := by
  rw [← rawTags]
  cases copy
  · exact (sent.firingAt valid).action R[25].actions[1] (by decide +kernel)
  · exact (sent.firingAt valid).action R[24].actions[1] (by decide +kernel)

private theorem localCardRun {ex i term bank tx un dr} (valid : Valid ex) (p : Payment ex i term bank tx un dr) :
    ∃ j, ex.trace.actionOccursAt (row "Running" [first tx,cls (lit "Terminal"),tags "Card" "Terminal" tx]) j ∧ j < tick i := by
  have act := rawCardRun valid p.copy p.sent
  have bound := p.authenticated.tx.trans p.terminalTxEq
  have pan : first tx = cls (F p.card "PAN") := by
    refine (congrArg first bound.symm).trans ?_
    simp only [cardTransaction,txnClass,transaction,firstPair]
  rw [bound,← pan] at act
  exact ⟨_,act,earlierTick (Nat.lt_trans p.sentBefore p.receivedBefore)⟩

theorem localTerminalCorrespondence {ex u actor peer role t} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (seen : ex.trace.actionOccursAt (row "Commit" [cls actor,cls peer,cls (terminalBody role t)]) u) :
    (∃ j, ex.trace.actionOccursAt (row "Running" [cls peer,cls actor,cls (terminalBody role t)]) j ∧ j < u) ∨ LocalException ex u := by
  obtain ⟨i,r,σ,fire,mem,rfl,same,roleCase⟩ := localCommitOrigin valid seen
  have profile : first (txAip (cls (finalTx σ))) = cls (lit "LocalAuth") ∧ first (cls (finalTx σ)) = cls (F σ "PAN") := localTxnProfile ..
  rw [show cls (terminalBody role t) = pair (cls role) (pair (cls (lit "Terminal")) (cls t)) by
    exact (binClass ..).trans (congrArg (pair _) (binClass ..)),same]
  rcases roleCase with ⟨r,p,a⟩ | ⟨rfl,r,p,a⟩ <;> rw [r,p,a]
  · rcases finalPayment valid adm θ sorts fire mem profile.1 profile.2 with accepted | leak
    · obtain ⟨pay⟩ := accepted
      exact Or.inl (profile.2 ▸ localCardRun valid pay)
    · exact Or.inr leak
  · obtain ⟨j,lt,τ,issuer,bank,term,_,tx⟩ := responseOrigin valid fire
    obtain ⟨k,ran,prior⟩ := issuerProcessing valid issuer
    exact Or.inl ⟨k,bank ▸ term ▸ tx ▸ ran,Std.lt_trans prior (earlierTick lt)⟩

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardLocalAuthorities
import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardLocalAgreement
import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardIssuerInjectivity

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem quietAt {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (no : ¬LocalException ex (tick i))
    (v : Var) (sort : v.sort ≠ .nat) (member : (⟨"Honest",false,[.var v]⟩ : Fact TheoryTerm) ∈ r.actions) :
    ¬Seen ex "Compromise" [cls (σ v)] := by
  intro ⟨k,leak⟩
  exact no ⟨σ v,(fire.sorted v).built (fun h => (sort h).elim),k,(fire.firingAt valid).action _ member,leak⟩

private theorem rawCardIssuer {ex i σ} (valid : Valid ex) (copy : Bool) (sent : Fire ex i (cardRule copy) σ) :
    ex.trace.actionOccursAt (row "Running" [cls (F σ "PAN"),cls (Pub σ "Issuer"),tags "Card" "Issuer" (cls (cardTransaction copy σ))]) (tick i) := by
  rw [← rawTags]
  cases copy
  · exact (sent.firingAt valid).action R[25].actions[2] (List.getElem_mem ..)
  · exact (sent.firingAt valid).action R[24].actions[2] (List.getElem_mem ..)

private theorem rawTerminalIssuer {ex i σ} (valid : Valid ex) (copy : Bool) (recv : Fire ex i (responseRule copy) σ) :
    ex.trace.actionOccursAt (row "Running" [cls (Pub σ "Terminal"),cls (Pub σ "Issuer"),tags "Terminal" "Issuer" (cls (terminalTransaction copy σ))]) (tick i) := by
  rw [← rawTags]
  cases copy
  · exact (recv.firingAt valid).action R[27].actions[1] (List.getElem_mem ..)
  · exact (recv.firingAt valid).action R[26].actions[1] (List.getElem_mem ..)

private theorem participantRuns {ex i term bank tx un dr} (valid : Valid ex) (p : Payment ex i term bank tx un dr) :
    before ex i (first tx) bank (lit "Card") tx ∧ before ex i term bank (lit "Terminal") tx := by
  have card := rawCardIssuer valid p.copy p.sent
  have terminal := rawTerminalIssuer valid p.copy p.received
  have bound := p.authenticated.tx.trans p.terminalTxEq
  have pan : first tx = cls (F p.card "PAN") := by
    refine (congrArg first bound.symm).trans ?_
    simp only [cardTransaction,txnClass,transaction,firstPair]
  rw [bound,← pan,p.cardBank,p.terminalBank] at card
  rw [p.terminalTxEq,p.terminalName,p.terminalBank] at terminal
  exact ⟨⟨_,card,earlierTick (Nat.lt_trans p.sentBefore p.receivedBefore)⟩,⟨_,terminal,earlierTick p.receivedBefore⟩⟩

theorem localIssuerCorrespondence {ex u actor peer role t} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (seen : ex.trace.actionOccursAt (row "Commit" [cls actor,cls peer,cls (body role t)]) u) :
    (∃ j, ex.trace.actionOccursAt (row "Running" [cls peer,cls actor,cls (body role t)]) j ∧ j < u) ∨ LocalException ex u := by
  classical
  obtain ⟨i,σ,fire,rfl,bank,tx,roleCase⟩ := commitOrigin valid seen
  by_cases leak : LocalException ex (tick i)
  · exact Or.inr leak
  have profile : first (txAip (cls (commitTx σ))) = cls (lit "LocalAuth") ∧ first (cls (commitTx σ)) = cls (F σ "PAN") := localTxnProfile ..
  obtain ⟨ca,un,dr,receipt⟩ := issuerRequest valid fire
  obtain rfl := samePaymentAuthority valid adm θ sorts fire receipt
  have quiet : BankQuiet ex (cls (Pub σ "Terminal")) (cls (Pub σ "Issuer")) (cls (Pub σ "CA")) (first (cls (commitTx σ))) := by
    rw [profile.2]
    exact ⟨quietAt valid fire leak ⟨"CA",.pub⟩ (by decide +kernel) (by decide +kernel),
      quietAt valid fire leak ⟨"Issuer",.pub⟩ (by decide +kernel) (by decide +kernel),
      quietAt valid fire leak ⟨"PAN",.fresh⟩ (by decide +kernel) (by decide +kernel),
      quietAt valid fire leak ⟨"Terminal",.pub⟩ (by decide +kernel) (by decide +kernel)⟩
  obtain ⟨pay⟩ := matchedReceipt valid adm θ sorts receipt profile.1 quiet
  obtain ⟨card,terminal⟩ := participantRuns valid pay
  rw [profile.2] at card
  left
  rw [show cls (body role t) = pair (cls role) (pair (cls (lit "Issuer")) (cls t)) by
    exact (binClass ..).trans (congrArg (pair _) (binClass ..)),bank,tx]
  rcases roleCase with ⟨r,p⟩ | ⟨r,p⟩ <;> rw [r,p]
  · exact card
  · exact terminal

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

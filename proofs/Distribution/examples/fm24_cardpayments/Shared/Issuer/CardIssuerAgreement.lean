import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardAgreementOrigins

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem copiedTxn (p d v x n a h id : M) :
    copied (cls (txn p (tuple d (lit "CopyIAD")) v x n a h id)) := by
  simp only [copied,txAip,txnClass,transaction,tuple,binClass,firstPair,restPair]

private theorem txnPan (p d v x n a h id : M) : first (cls (txn p d v x n a h id)) = cls p := by
  simp only [txnClass,transaction,firstPair]

/-- A checked request supplies events for both parties. The cryptogram binds
the terminal fields to the card and the secure channel binds the terminal to the issuer. -/
theorem checkedRuns {ex i term bank t} (valid : Valid ex) (history : CheckedReceipt ex i term bank t)
    (copy : copied t) (quiet : ¬ Seen ex "Compromise" [first t]) :
    before ex i (first t) bank (lit "Card") t ∧ before ex i term bank (lit "Terminal") t := by
  obtain ⟨j,tlt,τ,terminal,terminalID,terminalBank,terminalEq⟩ := history.1 copy
  obtain ⟨k,_,γ,issuer,issuerBank,issuerEq⟩ := history.2 copy
  have same := terminalEq.symm.trans issuerEq
  have ⟨pan,tail₁⟩ := rawParts same
  have ⟨aip,tail₂⟩ := rawParts tail₁
  have ⟨_,tail₃⟩ := rawParts tail₂
  have ⟨x,tail₄⟩ := rawParts tail₃
  have ⟨atc,tail₅⟩ := rawParts tail₄
  have ⟨ac,tail₆⟩ := rawParts tail₅
  have auth := (rawParts (rawParts tail₆).1).2
  obtain ⟨owner,ownerPan,ownerMK⟩ := registeredKey valid issuer R[33].premises[1] (.tail _ (.head _))
    (cls (F γ "PAN")) (cls (F γ "MK")) rfl rfl
  have ownerBank := issuingBank valid issuer owner R[33].premises[2] (by decide +kernel) (cls (Pub γ "Issuer")) rfl
    (congrArg (fun z => [z,cls (Pub γ "Issuer")]) ownerPan.symm)
  have visiblePan : first t = owner.pan := issuerEq ▸ (txnPan ..).trans ownerPan.symm
  have key : cls (V τ "AC") = cls (code (F owner.subst "MK") (V τ "ATC") (terminalX τ) (terminalAip τ) (terminalAuth τ)) := by
    refine ac.trans ?_
    change cls (code (F γ "MK") (V γ "ATC") (V γ "X") (copyAip γ "AIP_Data1") (V γ "IAD_MAC")) = _
    change cls (V τ "ATC") = cls (V γ "ATC") at atc
    change cls (terminalX τ) = cls (V γ "X") at x
    change cls (terminalAip τ) = cls (copyAip γ "AIP_Data1") at aip
    change cls (terminalAuth τ) = cls (V γ "IAD_MAC") at auth
    simp only [codeClass,← ownerMK,atc,x,aip,auth,Registration.master]
  have noLeak : ¬ Seen ex "Compromise" [owner.pan] := visiblePan ▸ quiet
  obtain ⟨n,nlt,δ,card,cardPan,cardBank,cardEq⟩ :=
    matchTransaction valid terminal owner noLeak (ownerPan.trans pan.symm) key
  constructor
  · refine ⟨tick n,?_,earlierTick (Nat.lt_trans nlt tlt)⟩
    have act := (card.firingAt valid).action R[24].actions[2] (by decide +kernel)
    change ex.trace.actionOccursAt (row "Running" [cls (F δ "PAN"),cls (Pub δ "Issuer"),cls (body (lit "Card") (cardTx δ))]) (tick n) at act
    simpa only [body,tuple,binClass,← visiblePan,← issuerBank,cardPan,cardBank,ownerBank,cardEq,← terminalEq] using act
  · refine ⟨tick j,?_,earlierTick tlt⟩
    have act := (terminal.firingAt valid).action R[26].actions[1] (by decide +kernel)
    change ex.trace.actionOccursAt (row "Running" [cls (Pub τ "Terminal"),cls (Pub τ "Issuer"),cls (body (lit "Terminal") (terminalTx τ))]) (tick j) at act
    simpa only [body,tuple,binClass,← terminalID,← terminalBank,← terminalEq] using act

theorem issuerRuns {ex i σ} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (fire : Fire ex i R[39] σ)
    (quiet : ¬ Seen ex "Compromise" [cls (F σ "PAN")]) :
    before ex i (cls (F σ "PAN")) (cls (Pub σ "Issuer")) (lit "Card") (cls (commitTx σ)) ∧
    before ex i (cls (Pub σ "Terminal")) (cls (Pub σ "Issuer")) (lit "Terminal") (cls (commitTx σ)) := by
  have seen := earlierInvariant valid i (carrying ex i) (fun f => historyStep valid adm θ sorts i f)
    fire (Nat.le_refl i) R[39].premises[0] (.head _) (by change "Issuer_Commits" ∈ historyNames; decide +kernel)
  have history : CheckedReceipt ex i (cls (Pub σ "Terminal")) (cls (Pub σ "Issuer")) (cls (commitTx σ)) := seen
  have pan : first (cls (commitTx σ)) = cls (F σ "PAN") := txnPan .. 
  simpa only [pan] using checkedRuns valid history (copiedTxn ..) (pan ▸ quiet)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

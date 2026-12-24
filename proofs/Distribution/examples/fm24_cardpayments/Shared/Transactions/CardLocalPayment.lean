import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardLocalReceipt

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev finalTx (σ : GS) := R[32].premises[0].args[8].inst σ
def LocalException (ex : Exe) (u : Rat) := ∃ a : M, a.Built deep.sig ∧ ∃ k,
  ex.trace.actionOccursAt (row "Honest" [cls a]) u ∧ ex.trace.actionOccursAt (row "Compromise" [cls a]) k

structure Payment (ex : Exe) (bound : Nat) (term bank tx un dr : C) where
  copy : Bool
  receiveAt : Nat
  receivedBefore : receiveAt < bound
  terminal : GS
  received : Fire ex receiveAt (responseRule copy) terminal
  terminalName : cls (Pub terminal "Terminal") = term
  terminalBank : cls (Pub terminal "Issuer") = bank
  terminalTxEq : cls (terminalTransaction copy terminal) = tx
  terminalUN : cls (V terminal "UN") = un
  terminalDR : cls (V terminal "DRRE") = dr
  sendAt : Nat
  sentBefore : sendAt < receiveAt
  card : GS
  sent : Fire ex sendAt (cardRule copy) card
  authenticated : ResponseFields copy card terminal
  cardBank : cls (Pub card "Issuer") = cls (Pub terminal "Issuer")

abbrev BankQuiet (ex : Exe) (term bank ca pan : C) := (¬ Seen ex "Compromise" [ca]) ∧ (¬ Seen ex "Compromise" [bank]) ∧
  (¬ Seen ex "Compromise" [pan]) ∧ ¬ Seen ex "Compromise" [term]

theorem matchedReceipt {ex i term bank ca tx un dr} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (receipt : LocalReceipt ex i term bank ca tx un dr)
    (localTag : first (txAip tx) = cls (lit "LocalAuth")) (quiet : BankQuiet ex term bank ca (first tx)) :
    Nonempty (Payment ex i term bank tx un dr) := by
  obtain ⟨copy,j,lt,τ,terminal,rfl,rfl,rfl,rfl,rfl,rfl⟩ := receipt
  have tag : first (txAip (cls (terminalTransaction copy τ))) = cls (V τ "AIP_Data1") := by
    simp only [terminalTransaction,txnClass,txAip,transaction,restPair,firstPair,responseAip,tuple,binClass]
  have pan : first (cls (terminalTransaction copy τ)) = cls (F τ "PAN") := by simp only [terminalTransaction,txnClass,transaction,firstPair]
  obtain ⟨n,nlt,δ,card,fields,bank⟩ := localResponse copy valid adm θ sorts terminal (tag.symm.trans localTag)
    ⟨quiet.1,quiet.2.1,pan ▸ quiet.2.2.1,quiet.2.2.2⟩
  exact ⟨⟨copy,j,lt,τ,terminal,rfl,rfl,rfl,rfl,rfl,n,nlt,δ,card,fields,bank⟩⟩

def finalRules := (allRules ++ [freshRule]).filter (fun r => r.name == "Terminal_Commits_ARQC_C8" || r.name == "Terminal_Commits_TC_C8")

theorem finalReceipt {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (mem : r ∈ finalRules) :
    LocalReceipt ex i (cls (Pub σ "Terminal")) (cls (Pub σ "Issuer")) (cls (Pub σ "CA")) (cls (finalTx σ)) (cls (V σ "UN")) (cls (V σ "DRRE")) := by
  first | change r ∈ [R[32],allRules[33]] at mem | change r ∈ [R[32]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  repeat' first | (rcases mem with rfl | mem) | subst mem
  all_goals
    apply (terminalNonce σ) ▸ (show LocalReceipt ex i _ _ _ _ (termNonce (cls (terminalX σ))) _ from ?_)
    exact localReceiptOf valid fire _ (.head _) (by first | exact Or.inl rfl | exact Or.inr rfl)

private def parties : List Var := [⟨"CA",.pub⟩,⟨"Issuer",.pub⟩,⟨"PAN",.fresh⟩,⟨"Terminal",.pub⟩]
private def allHonest (r : Rule) := parties.all (fun v => r.actions.contains ⟨"Honest",false,[.var v]⟩)

theorem finalQuiet {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (mem : r ∈ finalRules) :
    QuietParties ex σ ∨ LocalException ex (tick i) := by
  classical
  have all := List.all_eq_true.mp (show finalRules.all allHonest = true by decide +kernel) _ mem
  have exception (v : Var) (who : v ∈ parties) (leak : Seen ex "Compromise" [cls (σ v)]) : LocalException ex (tick i) := by
    have sort : v.sort ≠ .nat := fun h => by
      simp only [parties,List.mem_cons,List.not_mem_nil,or_false] at who
      rcases who with rfl | rfl | rfl | rfl <;> contradiction
    obtain ⟨k,seen⟩ := leak
    exact ⟨σ v,(fire.sorted v).built (fun h => (sort h).elim),k,(fire.firingAt valid).action ⟨"Honest",false,[.var v]⟩
      (List.contains_iff_mem.mp (List.all_eq_true.mp all v who)),seen⟩
  by_cases a : Seen ex "Compromise" [cls (Pub σ "CA")]
  · exact Or.inr (exception ⟨"CA",.pub⟩ (by decide +kernel) a)
  by_cases b : Seen ex "Compromise" [cls (Pub σ "Issuer")]
  · exact Or.inr (exception ⟨"Issuer",.pub⟩ (by decide +kernel) b)
  by_cases c : Seen ex "Compromise" [cls (F σ "PAN")]
  · exact Or.inr (exception ⟨"PAN",.fresh⟩ (by decide +kernel) c)
  by_cases t : Seen ex "Compromise" [cls (Pub σ "Terminal")]
  · exact Or.inr (exception ⟨"Terminal",.pub⟩ (by decide +kernel) t)
  exact Or.inl ⟨a,b,c,t⟩

theorem finalPayment {ex i r σ} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (fire : Fire ex i r σ) (mem : r ∈ finalRules)
    (auth : first (txAip (cls (finalTx σ))) = cls (lit "LocalAuth"))
    (pan : first (cls (finalTx σ)) = cls (F σ "PAN")) :
    Nonempty (Payment ex i (cls (Pub σ "Terminal")) (cls (Pub σ "Issuer")) (cls (finalTx σ)) (cls (V σ "UN")) (cls (V σ "DRRE"))) ∨ LocalException ex (tick i) := by
  rcases finalQuiet valid fire mem with quiet | leaked
  · exact Or.inl (matchedReceipt valid adm θ sorts (finalReceipt valid fire mem) auth ⟨quiet.1,quiet.2.1,pan ▸ quiet.2.2.1,quiet.2.2.2⟩)
  · exact Or.inr leaked

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

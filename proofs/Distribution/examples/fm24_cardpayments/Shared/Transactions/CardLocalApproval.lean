import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardLocalPayment

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem cardBinding {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "Shk") (args : (p.inst E σ).args = [cls (F σ "PAN"),cls (F σ "MK")]) :
    Binding ex (cls (F σ "PAN")) (cls (F σ "MK")) := by
  obtain ⟨a,pan,mk⟩ := registeredKey valid fire p mem _ _ name args
  rw [← pan,← mk]
  refine ⟨a.index,a.fire.within,?_,?_⟩
  · rw [a.fire.same]; exact .head _
  · rw [a.fire.same]; rfl

private theorem issuedApproval {ex} (copy : Bool) (σ : GS) (bound : Binding ex (cls (F σ "PAN")) (cls (F σ "MK"))) :
    Approved ex (cls (cardTransaction copy σ)) := by
  cases copy
  · simp only [cardTransaction,cardCode,storedIad,ite_false,Bool.false_eq_true,txnClass,codeClass,iadMode,responseAip,tuple,binClass]
    apply plainApproved bound
    rw [restPair]
    exact publicApart "NoCopyIAD".toUTF8 "CopyIAD".toUTF8 (by decide +kernel)
  · simp only [cardTransaction,cardCode,storedIad,ite_true,txnClass,codeClass,iadMode,responseAip,tuple,binClass]
    exact copyApproved bound _ _ _ _ _ _ _

theorem paymentApproved {ex i term bank tx un dr} (valid : Valid ex) (p : Payment ex i term bank tx un dr) :
    Approved ex tx := by
  rw [← p.terminalTxEq,← p.authenticated.tx]
  have keyMem (copy : Bool) : R[24].premises[2] ∈ (cardRule copy).premises := by cases copy <;> decide +kernel
  exact issuedApproval p.copy p.card (cardBinding valid p.sent R[24].premises[2] (keyMem _) rfl rfl)

private theorem declined {ex t j} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (seen : ex.trace.actionOccursAt (row "IssuerDeclines" [t]) j) :
    ¬ Approved ex t := by
  obtain ⟨ep,found,σ,_,fire,_,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[35],R[35].actions[1]),(R[36],R[36].actions[1])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · let a := copyAip σ "futherData"
    have binding := cardBinding valid fire R[35].premises[1] (List.getElem_mem ..) rfl rfl
    rw [← (List.cons.inj (congrArg Fact.args same)).1]
    have bad : cls (correct σ a (V σ "IAD_MAC")) ≠ cls (V σ "AC") :=
      neqAt valid adm θ sorts fire (p := R[35].actions[0]) (.head _)
        (deep.built_term (by intro h; contradiction) fire.sorted R[35].actions[0].args[0] (by decide +kernel)) rfl
    change ¬Approved ex (cls (tx σ a (V σ "AC") (copyIad σ)))
    unfold tx a copyAip copyIad
    simp only [tuple,binClass]
    apply copyRejected valid binding
    simpa only [correct,codeClass,a,copyAip,tuple,binClass,mac,pair,copyTag] using bad
  · let a := V σ "AIP"
    have binding := cardBinding valid fire R[36].premises[1] (List.getElem_mem ..) rfl rfl
    rw [← (List.cons.inj (congrArg Fact.args same)).1]
    have bad : cls (correct σ a (lit "0000")) ≠ cls (V σ "AC") :=
      neqAt valid adm θ sorts fire (p := R[36].actions[0]) (.head _)
        (deep.built_term (by intro h; contradiction) fire.sorted R[36].actions[0].args[0] (by decide +kernel)) rfl
    have eq : cls (.app "snd" [a]) ≠ copyTag := neqAt valid adm θ sorts fire (p := R[36].actions[2])
      (.tail _ (.tail _ (.head _))) (deep.built_term (by intro h; contradiction) fire.sorted R[36].actions[2].args[0] (by decide +kernel)) rfl
    change ¬Approved ex (cls (tx σ a (V σ "AC") (V σ "IAD")))
    unfold tx
    rw [txnClass]
    exact plainRejected valid binding _ _ _ _ _ _ _ (by simpa only [unoClass] using eq) (by simpa only [correct,codeClass,noIad] using bad)

private theorem localProfile (p mode cvm x n ac iad aid : M) :
    let t := cls (txn p (tuple (lit "LocalAuth") mode) cvm x n ac iad aid)
    first (txAip t) = cls (lit "LocalAuth") ∧ first t = cls p := by
  simp only [txnClass,txAip,transaction,firstPair,restPair,tuple,binClass,and_self]

theorem localAcceptance {ex u t} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (accept : ex.trace.actionOccursAt (row "TerminalAccepts" [t]) u) :
    (¬ Seen ex "IssuerDeclines" [t]) ∨ LocalException ex u := by
  obtain ⟨ep,found,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid accept
  first | change ep ∈ [(R[32],R[32].actions[0]),(allRules[33],allRules[33].actions[0])] at found
        | change ep ∈ [(R[32],R[32].actions[0])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  repeat' first | (rcases found with rfl | found) | subst found
  all_goals
    have profile : first (txAip (cls (finalTx σ))) = cls (lit "LocalAuth") ∧ first (cls (finalTx σ)) = cls (F σ "PAN") := localProfile ..
    have rowEq : cls (finalTx σ) = t := (List.cons.inj (congrArg Fact.args same)).1
    rcases finalPayment valid adm θ sorts fire (by first | exact .head _ | exact .tail _ (.head _)) profile.1 profile.2 with accepted | leaked
    · obtain ⟨pay⟩ := accepted
      have approved := paymentApproved valid pay
      rw [rowEq] at approved
      exact Or.inl (fun ⟨_,no⟩ => declined valid adm θ sorts no approved)
    · exact Or.inr leaked

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

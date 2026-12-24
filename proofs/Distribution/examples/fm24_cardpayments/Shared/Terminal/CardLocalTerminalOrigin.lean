import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardLocalTerminalLinearity
import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardLocalPayment
import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardTerminalResponseHistory

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem localCommitOrigin {ex u actor peer role t} (valid : Valid ex)
    (seen : ex.trace.actionOccursAt (row "Commit" [cls actor,cls peer,cls (terminalBody role t)]) u) :
    ∃ i r σ, Fire ex i r σ ∧ r ∈ finalRules ∧ u = tick i ∧ cls t = cls (finalTx σ) ∧
      ((cls role = cls (lit "Card") ∧ cls peer = cls (F σ "PAN") ∧ cls actor = cls (lit "Terminal")) ∨
       (r = R[32] ∧ cls role = cls (lit "Issuer") ∧ cls peer = cls (Pub σ "Issuer") ∧ cls actor = cls (Pub σ "Terminal"))) := by
  obtain ⟨ep,found,σ,i,fire,time,same⟩ := Execution.fired_of_action valid seen
  first | change ep ∈ [(R[32],R[32].actions[2]),(R[32],R[32].actions[3]),(allRules[33],allRules[33].actions[3]),
            (R[39],R[39].actions[0]),(R[39],R[39].actions[1])] at found
        | change ep ∈ [(R[32],R[32].actions[2]),(R[32],R[32].actions[3]),(R[39],R[39].actions[0]),(R[39],R[39].actions[1])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  repeat' first | (rcases found with rfl | found) | subst found
  all_goals
    have ⟨actorEq,rest⟩ := List.cons.inj (congrArg Fact.args same)
    have ⟨peerEq,third⟩ := List.cons.inj rest
    have ⟨roleEq,next⟩ := rawParts (List.cons.inj third).1
    have fields := rawParts next
    first
      | exact (publicApart "Issuer".toUTF8 "Terminal".toUTF8 (by decide +kernel) fields.1).elim
      | refine ⟨i,_,σ,fire,?_,time,fields.2.symm,?_⟩
  all_goals first
    | exact .head _
    | exact .tail _ (.head _)
    | exact Or.inl ⟨roleEq.symm,peerEq.symm,actorEq.symm⟩
    | exact Or.inr ⟨rfl,roleEq.symm,peerEq.symm,actorEq.symm⟩

private theorem txnCDOL (p a v x n c d id : M) : txX (cls (txn p a v x n c d id)) = cls x := by
  simp only [txX,txnClass,transaction,restPair,firstPair]

private theorem linearInput {ex i r σ} (f : Fire ex i r σ) (mem : r ∈ finalRules) : ∃ p ∈ r.premises,
    p.persistent = false ∧ p.name = R[32].premises[0].name ∧
    nestedNonce 3 (termNonce (txX (cls (finalTx σ)))) (p.inst E σ).args := by
  first | change r ∈ [R[32],allRules[33]] at mem | change r ∈ [R[32]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  repeat' first | (rcases mem with rfl | mem) | subst mem
  all_goals
    refine ⟨_,.head _,rfl,rfl,?_⟩
    apply congrArg some
    apply congrArg termNonce
    exact (show txX (cls (finalTx σ)) = cls (terminalX σ) from txnCDOL ..).symm

theorem localCommitTime {ex u v actor peer actor' peer' role t} (valid : Valid ex)
    (a : ex.trace.actionOccursAt (row "Commit" [cls actor,cls peer,cls (terminalBody role t)]) u)
    (b : ex.trace.actionOccursAt (row "Commit" [cls actor',cls peer',cls (terminalBody role t)]) v) : u = v := by
  obtain ⟨i,_,σ,f,mem,rfl,x,_⟩ := localCommitOrigin valid a
  obtain ⟨j,_,τ,g,mem',rfl,y,_⟩ := localCommitOrigin valid b
  obtain ⟨p,hp,lp,np,kp⟩ := linearInput f mem
  obtain ⟨q,hq,lq,nq,kq⟩ := linearInput g mem'
  rw [← x] at kp
  rw [← y] at kq
  exact congrArg tick (LinearStages.unique (oneLocalTerminal valid _) f g hp hq lp lq np nq kp kq)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

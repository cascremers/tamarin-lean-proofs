import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardTerminalAgreement
import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardOfflinePINRestriction

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem terminalCommitOrigin {ex u actor peer role t} (valid : Valid ex) (check : offlineNeedsPIN = true)
    (seen : ex.trace.actionOccursAt (row "Commit" [cls actor,cls peer,cls (terminalBody role t)]) u) :
    ∃ i σ, Fire ex i R[32] σ ∧ u = tick i ∧ cls t = cls (acceptTx σ) ∧
      ((cls role = cls (lit "Card") ∧ cls peer = cls (F σ "PAN") ∧ cls actor = cls (lit "Terminal")) ∨
       (cls role = cls (lit "Issuer") ∧ cls peer = cls (Pub σ "Issuer") ∧ cls actor = cls (Pub σ "Terminal"))) := by
  obtain ⟨ep,he,σ,i,fire,time,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ deep.emitters "Commit" at he
  by_cases off : ep.1.name = "Terminal_Commits_TC_C8"
  · obtain ⟨r,hr,inList⟩ := List.mem_flatMap.mp he
    obtain ⟨p,_,eq⟩ := List.mem_map.mp inList
    have sameRule : r = ep.1 := congrArg Prod.fst eq
    exact (offlineImpossible valid check (List.mem_filter.mpr ⟨sameRule ▸ hr,beq_iff_eq.mpr off⟩) fire).elim
  have main : ep ∈ (deep.emitters "Commit").filter (·.1.name != "Terminal_Commits_TC_C8") :=
    List.mem_filter.mpr ⟨he,bne_iff_ne.mpr off⟩
  change ep ∈ [(R[32],R[32].actions[2]),(R[32],R[32].actions[3]),(R[39],R[39].actions[0]),(R[39],R[39].actions[1])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with rfl | rfl | rfl | rfl
  all_goals
    have ⟨actorEq,rest⟩ := List.cons.inj (congrArg Fact.args same)
    have ⟨peerEq,third⟩ := List.cons.inj rest
    have ⟨roleEq,next⟩ := rawParts (List.cons.inj third).1
    have fields := rawParts next
  · exact ⟨i,σ,fire,time,fields.2.symm,Or.inl ⟨roleEq.symm,peerEq.symm,actorEq.symm⟩⟩
  · exact ⟨i,σ,fire,time,fields.2.symm,Or.inr ⟨roleEq.symm,peerEq.symm,actorEq.symm⟩⟩
  · exact (publicApart "Issuer".toUTF8 "Terminal".toUTF8 (by decide +kernel) fields.1).elim
  · exact (publicApart "Issuer".toUTF8 "Terminal".toUTF8 (by decide +kernel) fields.1).elim

theorem terminalCorrespondence {ex u actor peer role t} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (check : offlineNeedsPIN = true)
    (seen : ex.trace.actionOccursAt (row "Commit" [cls actor,cls peer,cls (terminalBody role t)]) u) :
    (∃ j, ex.trace.actionOccursAt (row "Running" [cls peer,cls actor,cls (terminalBody role t)]) j ∧ j < u) ∨ Exception ex u := by
  classical
  obtain ⟨i,σ,fire,rfl,same,roleCase⟩ := terminalCommitOrigin valid check seen
  by_cases leak : Seen ex "Compromise" [cls (F σ "PAN")]
  · obtain ⟨k,leak⟩ := leak
    exact Or.inr ⟨F σ "PAN",deep.built_term (by intro h; contradiction) fire.sorted R[32].actions[7].args[0]
      (by decide +kernel),k,(fire.firingAt valid).action R[32].actions[7] (by decide +kernel),leak⟩
  · obtain ⟨card,issuer⟩ := acceptRuns valid adm θ sorts fire leak
    left
    rw [show cls (terminalBody role t) = pair (cls role) (pair (cls (lit "Terminal")) (cls t)) by
      exact (binClass ..).trans (congrArg (pair _) (binClass ..)),same]
    rcases roleCase with ⟨r,p,a⟩ | ⟨r,p,a⟩ <;> rw [r,p,a]
    · exact card
    · exact issuer

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

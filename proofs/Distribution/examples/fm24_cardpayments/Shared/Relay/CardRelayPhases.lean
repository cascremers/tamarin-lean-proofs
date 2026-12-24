import Distribution.examples.fm24_cardpayments.Shared.Relay.CardRelayHistory
import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardOfflinePINRestriction

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem authenticatedPhases {ex atTime σ pan} (valid : Valid ex)
    (seen : ex.trace.actionOccursAt (row "Running" [pan,cls (lit "Terminal"),tags "Card" "Terminal" (cls (terminalTx σ))]) atTime) :
    Acted ex pan (cls (V σ "UN")) (cls (V σ "DRRE")) := by
  obtain ⟨ep,he,δ,i,fire,_,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[24],R[24].actions[1]),(R[24],R[24].actions[2]),(R[25],R[25].actions[1]),(R[25],R[25].actions[2]),
    (R[26],R[26].actions[1]),(R[27],R[27].actions[1]),(R[37],R[37].actions[1]),(R[38],R[38].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have ⟨actor,other⟩ := List.cons.inj (congrArg Fact.args same)
    have msg := (List.cons.inj (List.cons.inj other).2).1
    have raw : cls (terminalBody (lit "Card") (terminalTx σ)) = tags "Card" "Terminal" (cls (terminalTx σ)) :=
      (binClass ..).trans (congrArg (pair _) (binClass ..))
    have label := rawParts (msg.trans raw.symm)
    have view := rawParts label.2
    first
      | exact (publicApart "Issuer".toUTF8 "Terminal".toUTF8 (by decide +kernel) view.1).elim
      | exact (publicApart "Issuer".toUTF8 "Card".toUTF8 (by decide +kernel) label.1).elim
      | skip
  · have txEq : cls (cardTx δ) = cls (terminalTx σ) := view.2
    have t1 := (rawParts txEq).2
    have t2 := (rawParts t1).2
    have t3 := (rawParts t2).2
    have t4 := (rawParts t3).2
    have t5 := (rawParts t4).2
    have t6 := (rawParts t5).2
    have auth : cls (cardAuth δ) = cls (terminalAuth σ) := (rawParts (rawParts t6).1).2
    have macArgs := ConstructorOccurrence.application_fields "MAC" [V δ "SKi",cardAux δ] [V σ "SKi",terminalAux σ] (macOK _) auth
    have aux := (List.cons.inj (List.cons.inj macArgs).2).1
    have nonces := rawParts (rawParts (rawParts aux).2).2
    have c : cls (V δ "TRRE") = cls (V σ "UN") := nonces.1
    have d : cls (V δ "DRRE") = cls (V σ "DRRE") := (rawParts nonces.2).1
    change cls (F δ "PAN") = pan at actor
    rw [← actor,← c,← d]
    exact actionForCard valid fire
  · exact (publicApart "NoCopyIAD".toUTF8 "CopyIAD".toUTF8 (by decide +kernel)
      (rawParts (rawParts (rawParts view.2).2).1).2).elim

theorem relayPhases {ex u p c d} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (check : offlineNeedsPIN = true)
    (seen : ex.trace.actionOccursAt (row "CheckRelayResistance" [cls p,cls c,cls d]) u) :
    FastPhases ex (cls p) (cls c) (cls d) ∨ Exception ex u := by
  classical
  obtain ⟨ep,he,σ,i,fire,time,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ deep.emitters "CheckRelayResistance" at he
  by_cases off : ep.1.name = "Terminal_Commits_TC_C8"
  · obtain ⟨r,hr,inList⟩ := List.mem_flatMap.mp he
    obtain ⟨q,_,eq⟩ := List.mem_map.mp inList
    have sameRule : r = ep.1 := congrArg Prod.fst eq
    exact (offlineImpossible valid check (List.mem_filter.mpr ⟨sameRule ▸ hr,beq_iff_eq.mpr off⟩) fire).elim
  have main : ep ∈ (deep.emitters "CheckRelayResistance").filter (·.1.name != "Terminal_Commits_TC_C8") :=
    List.mem_filter.mpr ⟨he,bne_iff_ne.mpr off⟩
  change ep ∈ [(R[32],R[32].actions[1])] at main
  obtain rfl := List.mem_singleton.mp main
  obtain rfl := time
  have ⟨pan,other⟩ := List.cons.inj (congrArg Fact.args same)
  have ⟨un,rest⟩ := List.cons.inj other
  have dr := (List.cons.inj rest).1
  by_cases leak : Seen ex "Compromise" [cls (F σ "PAN")]
  · obtain ⟨k,leak⟩ := leak
    exact Or.inr ⟨F σ "PAN",deep.built_term (by intro h; contradiction) fire.sorted R[32].actions[7].args[0]
      (by decide +kernel),k,(fire.firingAt valid).action R[32].actions[7] (by decide +kernel),leak⟩
  · obtain ⟨⟨j,run,_⟩,_⟩ := acceptRuns valid adm θ sorts fire leak
    obtain ⟨_,τ,_,tx,challengeEq,responseEq,ended⟩ := receiptForTerminal valid fire
    rw [← tx] at run
    have action := authenticatedPhases valid run
    rw [challengeEq,responseEq] at action
    exact Or.inl (pan ▸ un ▸ dr ▸ orderedPhases valid ended action)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

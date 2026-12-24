import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardIssuerRequestHistory
import Distribution.examples.fm24_cardpayments.Shared.Relay.CardRelayNonceOrder

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable abbrev challenge (x : C) := first (rest (rest (rest (rest (rest (rest x))))))
private abbrev cdol (a b c d e f g h i : M) := tuple a (tuple b (tuple c (tuple d (tuple e (tuple f (tuple g (tuple h i)))))))
theorem challengeOf (a b c d e f u h i : M) : challenge (cls (cdol a b c d e f u h i)) = cls u := by
  simp only [challenge,cdol,tuple,binClass,firstPair,restPair]

def Started (ex : Exe) (u : C) := ∃ i σ, Fire ex i R[17] σ ∧ cls (F σ "UN") = u
def Ended (ex : Exe) (u d : C) := Started ex u ∧ ∃ i σ, Fire ex i R[19] σ ∧ cls (V σ "DRRE") = d
def Acted (ex : Exe) (p u d : C) := ∃ i σ, Fire ex i R[18] σ ∧
  cls (F σ "PAN") = p ∧ cls (V σ "TRRE") = u ∧ cls (F σ "DRRE") = d
def RelayReceipt (ex : Exe) (t u d : C) := copied t →
  ∃ i σ, Fire ex i R[26] σ ∧ cls (terminalTx σ) = t ∧ cls (V σ "UN") = u ∧ cls (V σ "DRRE") = d ∧ Ended ex u d

def relayStates := ["Terminal_Sent_ERRD_C8","Terminal_Sent_ReadRecord_C8","Terminal_Ready_For_Cryptogram_C8",
  "Terminal_Sent_GenerateAC_C8","Terminal_Ready_For_CVM_C8","Terminal_Processed_CVM_C8","Terminal_Requested_Online_Authz_C8",
  "Terminal_Sent_Transaction_to_Issuer_C8","Card_Responded_To_ERRD_C8","Card_Ready_For_Cryptogram_C8"]

private def relayHistory (ex : Exe) (p : GFact FV PV E) : Prop :=
  let v (k : Nat) := p.args[k]?.getD (cls (lit ""))
  match p.name with
  | "Card_Responded_To_ERRD_C8" | "Card_Ready_For_Cryptogram_C8" => Acted ex (v 0) (v 4) (v 5)
  | "Terminal_Sent_ERRD_C8" => Started ex (v 7)
  | "Terminal_Sent_ReadRecord_C8" => Ended ex (v 7) (v 8)
  | "Terminal_Ready_For_Cryptogram_C8" => Ended ex (v 6) (v 10)
  | "Terminal_Sent_GenerateAC_C8" => Ended ex (challenge (v 4)) (v 12)
  | "Terminal_Ready_For_CVM_C8" | "Terminal_Requested_Online_Authz_C8" | "Terminal_Sent_Transaction_to_Issuer_C8" =>
    RelayReceipt ex (v 8) (challenge (v 3)) (v 11)
  | "Terminal_Processed_CVM_C8" => RelayReceipt ex (v 8) (challenge (v 3)) (v 12)
  | _ => True

abbrev relayTracked (ex : Exe) (p : GFact FV PV E) := p.name ∈ relayStates → relayHistory ex p

theorem relayStep {ex i r σ} (fire : Fire ex i r σ) (mem : r ∈ allRules ++ [freshRule])
    (pre : ∀ p ∈ r.premises, relayTracked ex (p.inst E σ))
    (p : Fact TheoryTerm) (hm : p ∈ r.conclusions ++ r.actions) : relayTracked ex (p.inst E σ) := by
  intro hn
  have main : (r,p) ∈ deep.namedOutputs relayStates := List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨hm,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  change (r,p) ∈ [(R[17],R[17].conclusions[1]),(R[18],R[18].conclusions[0]),(R[19],R[19].conclusions[1]),
    (R[20],R[20].conclusions[1]),(R[21],R[21].conclusions[0]),(R[22],R[22].conclusions[0]),
    (R[23],R[23].conclusions[1]),(R[26],R[26].conclusions[0]),(R[27],R[27].conclusions[0]),
    (R[28],R[28].conclusions[0]),(R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0]),(R[31],R[31].conclusions[0])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact ⟨i,σ,fire,rfl⟩
  · exact ⟨i,σ,fire,rfl,rfl,rfl⟩
  · have prior := pre R[19].premises[0] (.head _) (by change "Terminal_Sent_ERRD_C8" ∈ relayStates; decide +kernel)
    exact ⟨prior,i,σ,fire,rfl⟩
  · exact pre R[20].premises[0] (.head _) (by change "Card_Responded_To_ERRD_C8" ∈ relayStates; decide +kernel)
  · exact pre R[21].premises[0] (.head _) (by change "Terminal_Sent_ReadRecord_C8" ∈ relayStates; decide +kernel)
  · exact pre R[22].premises[0] (.head _) (by change "Terminal_Sent_ReadRecord_C8" ∈ relayStates; decide +kernel)
  · have phases := pre R[23].premises[0] (.head _) (by change "Terminal_Ready_For_Cryptogram_C8" ∈ relayStates; decide +kernel)
    change Ended ex (challenge (cls (R[23].conclusions[1].args[4].inst σ))) (cls (V σ "DRRE"))
    rw [show challenge (cls (R[23].conclusions[1].args[4].inst σ)) = cls (V σ "UN") from challengeOf ..]
    exact phases
  · intro _
    have phases := pre R[26].premises[0] (.head _) (by change "Terminal_Sent_GenerateAC_C8" ∈ relayStates; decide +kernel)
    have un : challenge (cls (terminalX σ)) = cls (V σ "UN") := challengeOf ..
    exact ⟨i,σ,fire,rfl,un.symm,rfl,phases⟩
  · intro tag
    exact (publicApart "NoCopyIAD".toUTF8 "CopyIAD".toUTF8 (by decide +kernel)
      (by simpa only [copied,txAip,tuple,binClass,firstPair,restPair] using
        (show copied (cls (txn (F σ "PAN") (tuple (V σ "AIP_Data1") (lit "NoCopyIAD")) (V σ "CVM") (terminalX σ)
          (V σ "ATC") (V σ "AC") (V σ "IAD") (lit "C8"))) from tag))).elim
  · exact pre R[28].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ relayStates; decide +kernel)
  · exact pre R[29].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ relayStates; decide +kernel)
  · exact pre R[30].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ relayStates; decide +kernel)
  · exact pre R[31].premises[0] (.head _) (by change "Terminal_Processed_CVM_C8" ∈ relayStates; decide +kernel)

theorem actionForCard {ex i σ} (valid : Valid ex) (card : Fire ex i R[24] σ) :
    Acted ex (cls (F σ "PAN")) (cls (V σ "TRRE")) (cls (V σ "DRRE")) := by
  have h := Execution.Fired.premise_invariant valid (relayTracked ex) (fun fire => relayStep fire) card R[24].premises[0] (.head _)
    (by change "Card_Ready_For_Cryptogram_C8" ∈ relayStates; decide +kernel)
  exact h

theorem actionForPlainCard {ex i σ} (valid : Valid ex) (card : Fire ex i R[25] σ) :
    Acted ex (cls (F σ "PAN")) (cls (V σ "TRRE")) (cls (V σ "DRRE")) := by
  have h := Execution.Fired.premise_invariant valid (relayTracked ex) (fun fire => relayStep fire) card R[25].premises[0] (.head _)
    (by change "Card_Ready_For_Cryptogram_C8" ∈ relayStates; decide +kernel)
  exact h

theorem relayEndAt {ex i r σ} (valid : Valid ex) (receive : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "Terminal_Sent_GenerateAC_C8") :
    let v (k : Nat) := (p.inst E σ).args.getD k (cls (lit ""))
    Ended ex (challenge (v 4)) (v 12) := by
  have state := Execution.Fired.premise_invariant valid (relayTracked ex) (fun fire => relayStep fire) receive p mem
    (by change p.name ∈ relayStates; rw [name]; decide +kernel)
  unfold relayHistory at state
  rw [show (p.inst E σ).name = "Terminal_Sent_GenerateAC_C8" from name] at state
  exact state

def FastPhases (ex : Exe) (pan u d : C) := ∃ s a e,
  ex.trace.actionOccursAt (row "FastPhaseStarts" [u]) s ∧ ex.trace.actionOccursAt (row "FastPhaseAction" [pan]) a ∧
  ex.trace.actionOccursAt (row "FastPhaseEnds" [d]) e ∧ s < a ∧ a < e

theorem orderedPhases {ex pan u d} (valid : Valid ex) (ends : Ended ex u d) (act : Acted ex pan u d) :
    FastPhases ex pan u d := by
  obtain ⟨⟨s,α,start,un⟩,e,γ,finish,dr⟩ := ends
  obtain ⟨a,β,card,p,c,d'⟩ := act
  have before := nonceBeforeInput valid start card ⟨"UN",.fresh⟩ rfl (by decide +kernel)
    R[18].premises[1] (by decide +kernel) rfl (lit "EXCHANGE_RELAY_RESISTANCE_DATA") (V β "TRRE") rfl (Or.inr (c.trans un.symm))
  have after := nonceBeforeInput valid card finish ⟨"DRRE",.fresh⟩ rfl (by decide +kernel)
    R[19].premises[1] (by decide +kernel) rfl (V γ "DRRE") (lit "Timing_Data") rfl (Or.inl (dr.trans d'.symm))
  refine ⟨tick s,tick a,tick e,?_,?_,?_,by exact_mod_cast Nat.succ_lt_succ before,by exact_mod_cast Nat.succ_lt_succ after⟩
  · exact un ▸ (start.firingAt valid).action R[17].actions[0] (.head _)
  · exact p ▸ (card.firingAt valid).action R[18].actions[0] (.head _)
  · exact dr ▸ (finish.firingAt valid).action R[19].actions[0] (.head _)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

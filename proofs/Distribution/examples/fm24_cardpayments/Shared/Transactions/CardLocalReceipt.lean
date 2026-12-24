import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardLocalResponseOrigin
import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardIssuerRequestHistory

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- The terminal state retains the exact accepted response and the parties
whose compromise qualifies the transaction's authentication claim. -/
def LocalReceipt (ex : Exe) (bound : Nat) (term bank ca tx un dr : C) :=
  ∃ copy j, j < bound ∧ ∃ σ, Fire ex j (responseRule copy) σ ∧ cls (Pub σ "Terminal") = term ∧
    cls (Pub σ "Issuer") = bank ∧ cls (Pub σ "CA") = ca ∧ cls (terminalTransaction copy σ) = tx ∧
    cls (V σ "UN") = un ∧ cls (V σ "DRRE") = dr

private def receiptStates := ["Terminal_Ready_For_CVM_C8","Terminal_Processed_CVM_C8","Terminal_Requested_Online_Authz_C8",
  "Terminal_Sent_Transaction_to_Issuer_C8"]
noncomputable abbrev termNonce (x : C) := first (rest (rest (rest (rest (rest (rest x))))))
private def receiptState (ex : Exe) (bound : Nat) (p : GFact FV PV E) := p.name ∈ receiptStates →
  let v (k : Nat) := p.args.getD k (cls (lit ""))
  LocalReceipt ex bound (v 0) (v 1) (v 2) (v 8) (termNonce (v 3)) (v (if p.name == "Terminal_Processed_CVM_C8" then 12 else 11))

theorem terminalNonce (σ : GS) : termNonce (cls (terminalX σ)) = cls (V σ "UN") := by
  simp only [terminalX,termNonce,tuple,binClass,firstPair,restPair]

private theorem receiptStep {ex i r σ bound} (fire : Fire ex i r σ) (lt : i < bound) (member : r ∈ allRules ++ [freshRule])
    (pre : ∀ p ∈ r.premises, receiptState ex bound (p.inst E σ)) (p : Fact TheoryTerm) (mem : p ∈ r.conclusions) :
    receiptState ex bound (p.inst E σ) := by
  intro hn
  have main : (r,p) ∈ deep.namedOutputs receiptStates := List.mem_flatMap.mpr ⟨r,member,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨List.mem_append_left _ mem,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  change (r,p) ∈ [(R[26],R[26].conclusions[0]),(R[27],R[27].conclusions[0]),(R[28],R[28].conclusions[0]),
    (R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0]),(R[31],R[31].conclusions[0])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact ⟨true,i,lt,σ,fire,rfl,rfl,rfl,rfl,(terminalNonce σ).symm,rfl⟩
  · exact ⟨false,i,lt,σ,fire,rfl,rfl,rfl,rfl,(terminalNonce σ).symm,rfl⟩
  · exact pre R[28].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ receiptStates; decide +kernel)
  · exact pre R[29].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ receiptStates; decide +kernel)
  · exact pre R[30].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ receiptStates; decide +kernel)
  · exact pre R[31].premises[0] (.head _) (by change "Terminal_Processed_CVM_C8" ∈ receiptStates; decide +kernel)

theorem localReceiptOf {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (state : p.name = "Terminal_Sent_Transaction_to_Issuer_C8" ∨ p.name = "Terminal_Requested_Online_Authz_C8") :
    let v (k : Nat) := (p.inst E σ).args.getD k (cls (lit ""))
    LocalReceipt ex i (v 0) (v 1) (v 2) (v 8) (termNonce (v 3)) (v 11) := by
  have h := earlierInvariant valid i (receiptState ex i) (fun f lt m pre => receiptStep f lt m pre) fire (Nat.le_refl _) p mem
  rcases state with left | right
  all_goals
    specialize h (by change p.name ∈ receiptStates; first | rw [left]; decide +kernel | rw [right]; decide +kernel)
    change LocalReceipt _ _ _ _ _ _ _ ((p.inst E σ).args.getD (if p.name == "Terminal_Processed_CVM_C8" then 12 else 11) _) at h
    first | rw [left] at h | rw [right] at h
    exact h

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

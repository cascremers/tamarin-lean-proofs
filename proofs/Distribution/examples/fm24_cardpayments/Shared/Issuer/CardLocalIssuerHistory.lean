import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardLocalPayment
import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardAgreementOrigins

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def RequestReceipt (ex : Exe) (bound : Nat) (term bank t : C) :=
  ∃ ca un dr, LocalReceipt ex bound term bank ca t un dr

private def issuedHistory (ex : Exe) (bound : Nat) (f : GFact FV PV E) : Prop :=
  let v (k : Nat) := f.args.getD k (cls (lit ""))
  match f.name with
  | "Terminal_Ready_For_CVM_C8" | "Terminal_Processed_CVM_C8" => RequestReceipt ex bound (v 0) (v 1) (v 8)
  | "Send" | "Recv" => ∀ ch t pin, v 2 = pair ch one → v 3 = pair t pin → RequestReceipt ex bound (v 0) (v 1) t
  | "Issuer_Checked_AC" | "Issuer_Commits" => RequestReceipt ex bound (v 1) (v 0) (v 2)
  | _ => True

private abbrev routedReceipt (ex : Exe) (bound : Nat) (f : GFact FV PV E) := f.name ∈ historyNames → issuedHistory ex bound f

private theorem issuedStep {ex i r σ bound} (fire : Fire ex i r σ) (lt : i < bound) (mem : r ∈ allRules ++ [freshRule])
    (pre : ∀ p ∈ r.premises, routedReceipt ex bound (p.inst E σ))
    (p : Fact TheoryTerm) (hm : p ∈ r.conclusions) : routedReceipt ex bound (p.inst E σ) := by
  intro hn
  have main : (r,p) ∈ deep.namedOutputs historyNames := List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨List.mem_append_left _ hm,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  change (r,p) ∈ [(R[0],R[0].conclusions[0]),(R[26],R[26].conclusions[0]),(R[27],R[27].conclusions[0]),
    (R[28],R[28].conclusions[0]),(R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0]),
    (R[31],R[31].conclusions[1]),(R[33],R[33].conclusions[0]),(R[34],R[34].conclusions[0]),
    (R[37],R[37].conclusions[0]),(R[38],R[38].conclusions[0]),(R[39],R[39].conclusions[0])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact pre R[0].premises[0] (.head _) (by change "Send" ∈ historyNames; decide +kernel)
  · exact ⟨_,_,_,true,i,lt,σ,fire,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,_,_,false,i,lt,σ,fire,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact pre R[28].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ historyNames; decide +kernel)
  · exact pre R[29].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ historyNames; decide +kernel)
  · exact pre R[30].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ historyNames; decide +kernel)
  · intro ch t pin _ payload
    have eq : cls (V σ "transaction") = t := (pairEq ((binClass _ _ _).symm.trans payload)).1
    rw [← eq]
    exact pre R[31].premises[0] (.head _) (by change "Terminal_Processed_CVM_C8" ∈ historyNames; decide +kernel)
  · have recv := pre R[33].premises[0] (.head _) (by change "Recv" ∈ historyNames; decide +kernel)
    exact recv _ _ _ (binClass ..) (binClass ..)
  · have recv := pre R[34].premises[0] (.head _) (by change "Recv" ∈ historyNames; decide +kernel)
    exact recv _ _ _ (binClass ..) (binClass ..)
  · exact pre R[37].premises[0] (.head _) (by change "Issuer_Checked_AC" ∈ historyNames; decide +kernel)
  · exact pre R[38].premises[0] (.head _) (by change "Issuer_Checked_AC" ∈ historyNames; decide +kernel)
  · intro ch _ _ header _
    exact (oneNeTwo (pairEq ((binClass _ _ _).symm.trans header)).2.symm).elim

theorem issuerRequest {ex i σ} (valid : Valid ex) (fire : Fire ex i R[39] σ) :
    RequestReceipt ex i (cls (Pub σ "Terminal")) (cls (Pub σ "Issuer")) (cls (commitTx σ)) := by
  exact earlierInvariant valid i (routedReceipt ex i) (fun f lt m pre => issuedStep f lt m pre)
    fire (Nat.le_refl _) R[39].premises[0] (.head _) (by change "Issuer_Commits" ∈ historyNames; decide +kernel)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

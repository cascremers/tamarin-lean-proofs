import External.tls13_draft10.proof_partial_mutual_secrets.CachedConfig
import TamarinDyLean.ProtocolProofs.ConstructorFields

namespace TLS_13_secrets.TicketOrigin
open Tamarin.Semantics GroundExecution ServerCredentials CachedConfig
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev field (p : GFact FV PV E) (i : Nat) := p.args[i]?.getD (cls (lit ""))
abbrev party (client : Bool) : Nat := if client then 2 else 0
abbrev root := R[16].conclusions[1].args[3]
abbrev Ticket (σ : GSubst FV PV) := cls (root.inst σ)
abbrev useRule (client : Bool) := if client then R[23] else R[24]
abbrev finishRule (client : Bool) := if client then R[17] else R[16]
abbrev Use (ex : Exe) (client : Bool) (bound : Nat) (owner rs : Q) :=
  ∃ σ i, i < bound ∧ Execution.Fired T ex i (useRule client) σ ∧ cls (pub σ "S") = owner ∧ cls (v σ "rs") = rs
abbrev Origin (ex : Exe) (client : Bool) (bound : Nat) (owner rs : Q) :=
  (∃ σ i, i < bound ∧ Execution.Fired T ex i R[22] σ ∧ cls (pub σ "S") = owner ∧ cls (fresh σ "rs") = rs) ∨
  (∃ σ i, i < bound ∧ Execution.Fired T ex i (finishRule client) σ ∧ cls (pub σ "S") = owner ∧ Ticket σ = rs)

theorem origin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {client i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = if client then "StoreClientPSK" else "StoreServerPSK") :
    Origin ex client i (field (p.inst E σ) (party client)) (field (p.inst E σ) 3) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid p mem
    rw [name] at he
    rw [← eq]
    cases client
    · change ep ∈ [(R[16],R[16].conclusions[1]),(R[22],R[22].conclusions[1]),(R[24],R[24].conclusions[0])] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inr ⟨τ,j,lt,made,rfl,rfl⟩
      · exact Or.inl ⟨τ,j,lt,made,rfl,rfl⟩
      · rcases ih j lt made R[24].premises[0] (List.getElem_mem ..) rfl with ⟨κ,k,h,a,b,c⟩ | ⟨κ,k,h,a,b,c⟩
        · exact Or.inl ⟨κ,k,Nat.lt_trans h lt,a,b,c⟩
        · exact Or.inr ⟨κ,k,Nat.lt_trans h lt,a,b,c⟩
    · change ep ∈ [(R[17],R[17].conclusions[1]),(R[22],R[22].conclusions[0]),(R[23],R[23].conclusions[0])] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inr ⟨τ,j,lt,made,rfl,rfl⟩
      · exact Or.inl ⟨τ,j,lt,made,rfl,rfl⟩
      · rcases ih j lt made R[23].premises[0] (List.getElem_mem ..) rfl with ⟨κ,k,h,a,b,c⟩ | ⟨κ,k,h,a,b,c⟩
        · exact Or.inl ⟨κ,k,Nat.lt_trans h lt,a,b,c⟩
        · exact Or.inr ⟨κ,k,Nat.lt_trans h lt,a,b,c⟩

theorem ofUse {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {client i σ}
    (fire : Execution.Fired T ex i (useRule client) σ) : Origin ex client i (cls (pub σ "S")) (cls (v σ "rs")) := by
  cases client
  · exact origin valid fire R[24].premises[0] (List.getElem_mem ..) rfl
  · exact origin valid fire R[23].premises[0] (List.getElem_mem ..) rfl

private def groupModel : EquationModel FV PV Exposure.Bits :=
  ⟨fun _ => Exposure.clear,fun _ _ => true,fun f xs => (Exposure.operation f).run xs⟩
private theorem groupSound : groupModel.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
    | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
    | funext p; exact (Bool.xor_assoc ..).symm
    | funext p; exact Bool.xor_comm ..
    | funext p; exact Bool.xor_false ..
    | funext p; exact Bool.xor_self ..

def Group (x : Q) := groupModel.onClass groupSound x [] = true
theorem notGroup {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {side i owner rs}
    (prior : Use ex side i owner rs) : ¬ Group rs := by
  obtain ⟨σ,k,_,fire,_,rfl⟩ := prior
  rcases ofUse valid fire with ⟨τ,_,_,enrolled,_,eq⟩ | ⟨τ,_,_,_,_,eq⟩
  · obtain ⟨n,value⟩ := enrolled.sorted ⟨"rs",.fresh⟩
    change fresh τ "rs" = .fresh n at value
    rw [← eq,value]
    exact Bool.noConfusion
  · rw [← eq]
    exact Bool.noConfusion

theorem freshNeTicket {ex : Exe} {i σ} (fire : Execution.Fired T ex i R[22] σ) (τ : GSubst FV PV) :
    cls (fresh σ "rs") ≠ Ticket τ := by
  obtain ⟨n,h⟩ := fire.sorted ⟨"rs",.fresh⟩
  change fresh σ "rs" = .fresh n at h
  rw [h]
  intro eq
  have bit := congrFun (congrArg ((Exposure.model n).onClass (Exposure.respects allowed _)) eq) []
  change decide (n = n) = false at bit
  simp at bit

private theorem kdfSound (f : String) (hf : f ∈ ["HKDF","HKDFExpand"]) (g : ConstructorOccurrence.Guard E) :
    (ConstructorOccurrence.model f g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he hf
    rcases hf with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

private theorem unary (f : String) (hf : f ∈ ["HKDF","HKDFExpand"]) {a b : Message}
    (eq : cls (.app f [a]) = cls (.app f [b])) : cls a = cls b :=
  (List.cons.inj (ConstructorOccurrence.application_fields f [a] [b] (kdfSound f hf _) eq)).1

theorem fields {σ τ : GSubst FV PV} (same : Ticket σ = Ticket τ) :
    cls (v σ "ss") = cls (v τ "ss") ∧ cls (v σ "messages") = cls (v τ "messages") := by
  have ps := parts (unary "HKDFExpand" (by decide) same)
  have ss := unary "HKDF" (by decide) (parts (unary "HKDF" (by decide) ps.1)).1
  exact ⟨(parts (parts ss).2).1,SignatureOccurrence.hash_injective allowed (SignatureOccurrence.hash_injective allowed (parts (parts ps.2).2).1)⟩

end TLS_13_secrets.TicketOrigin

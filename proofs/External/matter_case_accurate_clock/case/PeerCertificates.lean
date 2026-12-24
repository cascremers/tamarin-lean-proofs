import External.matter_case_accurate_clock.case.SigningKeys
import External.matter_case_accurate_clock.case.Signatures

namespace MatterCASE.PeerCertificates
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem root {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Fabric")
    {rootKey : M} (key : (p.inst E σ).args[1]? = some (cls rootKey)) :
    ∃ τ j, Execution.Fired T ex j R[0] τ ∧ cls rootKey = cls (pk (fresh τ "rootSk")) := by
  obtain ⟨ep,he,τ,j,_,registered,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[0],R[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,j,registered,(Option.some.inj ((col eq 1).trans key)).symm⟩

private theorem shareNeFresh (x : M) (n : FV) : cls (share x) ≠ cls (.fresh n) := by
  intro eq
  have bit := congrFun (congrArg ((Exposure.model n).onClass (modelOK n)) eq) []
  change false = decide (n = n) at bit
  simp at bit

private theorem freshNePair (n : FV) (x y : M) : cls (.fresh n) ≠ cls (pair x y) := by
  intro eq
  have bit := congrFun (congrArg ((Exposure.model n).onClass (modelOK n)) eq) []
  change decide (n = n) = false at bit
  simp at bit

theorem commissioned {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (z : Var) (t : TheoryTerm) (ha : t ∈ p.args) (visible : .variable z ∈ (SignatureOccurrence.encode t).fields)
    {node pubKey rootKey : M} {ρ j} (fabric : Execution.Fired T ex j R[0] ρ)
    (rootEq : cls rootKey = cls (pk (fresh ρ "rootSk")))
    (verified : cls (.app "verify" [σ z,triple node (fresh σ "fid") pubKey,rootKey]) = cls (.app "true" [])) :
    ∃ τ k, Execution.Fired T ex k R[1] τ ∧ cls (fresh τ "nid") = cls node ∧ cls (pk (fresh τ "NOsK")) = cls pubKey := by
  obtain ⟨ep,hm,τ,k,_,made,hit⟩ := origin valid fire p hp z t ha visible verified
  change ep ∈ [sites[0],sites[0],sites[2],sites[2],sites[4],sites[5]] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hm
  rcases hm with rfl | rfl | rfl | rfl
  all_goals have h := matched hit
  · exact ⟨τ,k,made,(parts h.1).1,(parts (parts h.1).2).2⟩
  · have collision := (parts (parts h.1).2).1
    obtain ⟨n,value⟩ := fire.sorted ⟨"fid",.fresh⟩
    change fresh σ "fid" = .fresh n at value
    exact (shareNeFresh _ n (collision.trans (congrArg cls value))).elim
  · have collision := (parts (parts h.1).2).1
    obtain ⟨n,value⟩ := fire.sorted ⟨"fid",.fresh⟩
    change fresh σ "fid" = .fresh n at value
    exact (shareNeFresh _ n (collision.trans (congrArg cls value))).elim
  · exact (rootHidden valid fabric made (injectivePk (h.2.trans rootEq))).elim

def Generated (ex : Exe) (publicKey : Q) : Prop :=
  (∃ τ j, Execution.Fired T ex j R[7] τ ∧ cls (share (fresh τ "iEphsK")) = publicKey) ∨
  (∃ τ j, Execution.Fired T ex j R[8] τ ∧ cls (share (fresh τ "rEphsK")) = publicKey)

theorem localI {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[9] σ) : Generated ex (cls (share (fresh σ "iEphsK"))) := by
  obtain ⟨ep,he,τ,j,_,before,eq⟩ := fire.origin valid R[9].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact Or.inl ⟨τ,j,before,Msg.cls_eq_iff.mpr (EqE.cong "exp" [.pub "g".toUTF8] []
    (Msg.cls_eq_iff.mp (Option.some.inj (col eq 3))))⟩

theorem localR {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[10] σ) : Generated ex (cls (share (fresh σ "rEphsK"))) := by
  obtain ⟨ep,he,τ,j,_,before,eq⟩ := fire.origin valid R[10].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact Or.inr ⟨τ,j,before,Msg.cls_eq_iff.mpr (EqE.cong "exp" [.pub "g".toUTF8] []
    (Msg.cls_eq_iff.mp (Option.some.inj (col eq 2))))⟩

theorem peerShare {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (z : Var) (t : TheoryTerm) (ha : t ∈ p.args) (visible : .variable z ∈ (SignatureOccurrence.encode t).fields)
    {body certSig peer localKey pubKey : M} {ρ j} (registered : Execution.Fired T ex j R[1] ρ)
    (key : cls pubKey = cls (pk (fresh ρ "NOsK"))) (honest : ¬ LeakBefore ex "Leak_NOsK" (cls (fresh ρ "nid")) i)
    (verified : cls (.app "verify" [σ z,triple (pair body certSig) peer localKey,pubKey]) = cls (.app "true" [])) :
    Generated ex (cls peer) := by
  obtain ⟨ep,hm,τ,k,lt,made,hit⟩ := origin valid fire p hp z t ha visible verified
  change ep ∈ [sites[0],sites[0],sites[2],sites[2],sites[4],sites[5]] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hm
  rcases hm with rfl | rfl | rfl | rfl
  all_goals have h := matched hit
  · obtain ⟨n,value⟩ := made.sorted ⟨"nid",.fresh⟩
    change fresh τ "nid" = .fresh n at value
    exact (freshNePair n body certSig ((congrArg cls value).symm.trans (parts h.1).1)).elim
  · exact Or.inr ⟨τ,k,made,(parts (parts h.1).2).1⟩
  · have shareEq : cls (share (fresh τ "iEphsK")) = cls peer := (parts (parts h.1).2).1
    exact shareEq ▸ localI valid made
  · exact (nodeHidden valid registered made (fun ⟨l,leak,earlier⟩ =>
      honest ⟨l,leak,Std.lt_trans earlier (by exact_mod_cast Nat.succ_lt_succ lt)⟩)
      (injectivePk (h.2.trans key))).elim

end MatterCASE.PeerCertificates

import External.matter_case.case.Variants.LKGT.SigmaKeys
import External.matter_case.case.Variants.LKGT.PeerCertificates

namespace MatterCASE.SigmaShares
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures SigmaKeys PeerCertificates

abbrev digest (m : M) : M := .app "h" [m]
theorem digestInj {x y : M} (h : cls (digest x) = cls (digest y)) : cls x = cls y :=
  (List.cons.inj (ConstructorOccurrence.application_fields "h" [x] [y] (symbolSound (by decide) _) h)).1

theorem earlierLeak {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Fabric")
    {fid : Q} {ipk tail : M} (idField : (p.inst E σ).args[0]? = some fid) (keyField : (p.inst E σ).args[2]? = some (cls ipk))
    {j τ} (lt : j < i) (app : Execution.Fired T ex j rules[31] τ)
    (salt : cls (v τ "x2") = cls (pair ipk tail)) : LeakBefore ex "Leak_IPK" fid i := by
  obtain ⟨ρ,n,registered,id,key⟩ := registration valid fire p mem name idField keyField
  obtain ⟨k,κ,before,leak,matchId⟩ := FabricSecrecy.beforeKeyDerivation valid registered app
    (salt.trans (pairClassCong key.symm rfl))
  refine ⟨((k+1 : Nat) : Rat),?_,?_⟩
  · rw [← id,← matchId]
    exact (leak.firingAt valid).action R[5].actions[0] (List.getElem_mem ..)
  · exact_mod_cast Nat.add_lt_add_right (Nat.lt_trans before lt) 1

theorem initiator {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[10] σ) :
    Generated ex (cls (v σ "rEphpK")) ∨ LeakBefore ex "Leak_IPK" (cls (fresh σ "fid")) i := by
  rcases receivedI valid fire with ⟨τ,j,_,sent,eq⟩ | ⟨τ,j,lt,app,eq⟩
  · have salt := (List.cons.inj (List.cons.inj eq).2).1
    exact Or.inl (Or.inr ⟨τ,j,sent,(parts (parts (parts salt).2).2).1⟩)
  · exact Or.inr (earlierLeak valid fire R[10].premises[3] (List.getElem_mem ..) rfl rfl rfl lt app
      (List.cons.inj (List.cons.inj eq).2).1)

theorem responder {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[11] σ) :
    Generated ex (cls (v σ "iEphpK")) ∨ LeakBefore ex "Leak_IPK" (cls (fresh σ "fid")) i := by
  rcases receivedR valid fire with ⟨τ,j,_,sent,eq⟩ | ⟨τ,j,lt,app,eq⟩
  · have salt := (List.cons.inj (List.cons.inj eq).2).1
    have msg1 := (parts (digestInj (parts salt).2)).1
    obtain ⟨ep,he,ρ,k,_,madeI,left⟩ := sent.origin valid R[10].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[8],R[8].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨ep,he,κ,l,_,madeR,right⟩ := fire.origin valid R[11].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[9],R[9].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have same := ((Option.some.inj (col left 4)).trans msg1).trans (Option.some.inj (col right 4)).symm
    have shareEq := (parts (parts (parts (parts (parts same).2).2).2).2).1
    exact Or.inl (Or.inl ⟨ρ,k,madeI,shareEq.trans (Option.some.inj (col right 3))⟩)
  · exact Or.inr (earlierLeak valid fire R[11].premises[2] (List.getElem_mem ..) rfl rfl rfl lt app
      (List.cons.inj (List.cons.inj eq).2).1)

end MatterCASE.SigmaShares

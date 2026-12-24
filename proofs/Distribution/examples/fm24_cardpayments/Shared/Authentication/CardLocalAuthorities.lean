import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardLocalIssuerHistory

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def RegisteredCA (ex : Exe) (bank ca : C) := ∃ i σ, Fire ex i R[5] σ ∧
  cls (Pub σ "Issuer") = bank ∧ cls (Pub σ "CA") = ca

private theorem registeredAt {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "IssuingCA")
    (args : (p.inst E σ).args = [cls (Pub σ "Issuer"),cls (Pub σ "CA")]) :
    RegisteredCA ex (cls (Pub σ "Issuer")) (cls (Pub σ "CA")) := by
  obtain ⟨ep,found,τ,j,_,registered,same⟩ := fire.origin valid p mem
  rw [name] at found
  change ep ∈ [(R[5],R[5].conclusions[2])] at found
  obtain rfl := List.mem_singleton.mp found
  have eq := List.cons.inj ((congrArg Fact.args same).trans args)
  exact ⟨j,τ,registered,eq.1,(List.cons.inj eq.2).1⟩

private theorem uniqueCA {ex bank ca ca'} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (a : RegisteredCA ex bank ca) (b : RegisteredCA ex bank ca') : ca = ca' := by
  obtain ⟨i,σ,f,bank,ca⟩ := a
  obtain ⟨j,τ,g,bank',ca'⟩ := b
  have h := (f.firingAt valid).action R[5].actions[0] (.head _)
  have k := (g.firingAt valid).action R[5].actions[0] (.head _)
  change ex.trace.actionOccursAt (row "Once" [cls (Pub σ "Issuer")]) (tick i) at h
  change ex.trace.actionOccursAt (row "Once" [cls (Pub τ "Issuer")]) (tick j) at k
  rw [bank'.trans bank.symm] at k
  have built := deep.built_term (by intro h; contradiction) f.sorted R[5].actions[0].args[0] (by decide +kernel)
  have time : tick i = tick j := adm.2 deep.restrictions[2] (List.getElem_mem ..) θ sorts _ built _ _ ⟨h,k⟩
  have eq : i + 1 = j + 1 := by exact_mod_cast time
  obtain rfl : i = j := by omega
  have caEq : cls (Pub σ "CA") = cls (Pub τ "CA") := Option.some.inj
    (congrArg (fun r : GroundRuleInstance FV PV E => r.conclusions[2]? >>= (·.args[1]?)) (f.same.symm.trans g.same))
  exact ca.symm.trans (caEq.trans ca')

private theorem receiptCA {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Terminal_Sent_GenerateAC_C8")
    (bank : (p.inst E σ).args[2]? = some (cls (Pub σ "Issuer")))
    (ca : (p.inst E σ).args[3]? = some (cls (Pub σ "CA"))) :
    RegisteredCA ex (cls (Pub σ "Issuer")) (cls (Pub σ "CA")) := by
  obtain ⟨ep,h,_,_,_,req,eq⟩ := fire.origin valid p mem
  rw [name] at h
  change ep ∈ [(R[23],R[23].conclusions[1])] at h
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨ep,h,τ,_,_,read,eq'⟩ := req.origin valid R[23].premises[0] (.head _)
  change ep ∈ [(R[21],R[21].conclusions[0]),(R[22],R[22].conclusions[0])] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  all_goals
    have eb : cls (Pub τ "Issuer") = cls (Pub σ "Issuer") := Option.some.inj ((factColumn eq' 2).trans ((factColumn eq 2).trans bank))
    have ea : cls (Pub τ "CA") = cls (Pub σ "CA") := Option.some.inj ((factColumn eq' 3).trans ((factColumn eq 3).trans ca))
    rw [← eb,← ea]
    exact registeredAt valid read _ (.tail _ (.tail _ (.head _))) rfl rfl

theorem samePaymentAuthority {ex i bound σ term ca tx un dr} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (issuer : Fire ex i R[39] σ)
    (receipt : LocalReceipt ex bound term (cls (Pub σ "Issuer")) ca tx un dr) : ca = cls (Pub σ "CA") := by
  obtain ⟨copy,j,_,τ,terminal,_,bank,authority,_,_,_⟩ := receipt
  have left : RegisteredCA ex (cls (Pub τ "Issuer")) (cls (Pub τ "CA")) := by
    cases copy <;> exact receiptCA valid terminal _ (.head _) rfl rfl rfl
  exact uniqueCA valid adm θ sorts (bank ▸ authority ▸ left)
    (registeredAt valid issuer R[39].premises[3] (List.getElem_mem ..) rfl rfl)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication

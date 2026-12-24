import External.emverify_visa_dda.Visa_DDA_Low_Fix.Certificates

namespace Visa_DDA_Low_Fix.CardAccount
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
private theorem distinctCards {i j σ τ} (mc : Execution.Fired T ex i R[12] σ) (visa : Execution.Fired T ex j R[39] τ) :
    cls (fr σ "PAN") ≠ cls (fr τ "PAN") := by
  intro eq
  have same := mc.allocationConclusionNames visa valid (cleanFresh _) (x := freshTerm "PAN") (y := freshTerm "PAN")
    (List.getElem_mem (n := 0) (by decide)) (List.getElem_mem (n := 0) (by decide)) eq
  contradiction

include valid in
theorem privateCard {i j σ τ r} (use : Execution.Fired T ex i r σ) (visa : Execution.Fired T ex j R[39] τ)
    (registered : Issuer.visa.fact ∈ r.premises) (eq : cls (fr σ "privkCard") = cls (fr τ "privkCard")) :
    cls (fr σ "PAN") = cls (fr τ "PAN") := by
  obtain ⟨b,ρ,k,start,_,id,key⟩ := SigningRegistration.origin valid use Issuer.visa.fact registered (by decide)
    (principal := cls (fr σ "PAN")) (key := cls (fr σ "privkCard")) rfl
  exact id.symm.trans (identify valid (b := .visa) start visa (key.trans eq)).2

include valid in
theorem noMastercardAIP {i j σ τ r} (use : Execution.Fired T ex i r σ) (visa : Execution.Fired T ex j R[39] τ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "AIP")
    (id : (p.inst E σ).args[0]? = some (cls (fr τ "PAN"))) : False := by
  obtain ⟨ep,he,ρ,k,_,mc,same⟩ := use.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[12],R[12].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact distinctCards valid mc visa (Option.some.inj ((col (congrArg Fact.args same) 0).trans id))

include valid in
theorem noInternalAuth {i j σ τ} (use : Execution.Fired T ex i R[24] σ) (visa : Execution.Fired T ex j R[39] τ)
    (id : cls (fr σ "PAN") = cls (fr τ "PAN")) : False := by
  obtain ⟨ep,he,ρ,k,_,record,same⟩ := use.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  exact noMastercardAIP valid record visa R[19].premises[2] (List.getElem_mem ..) rfl
    ((col (congrArg Fact.args same) 0).trans (congrArg some id))

include valid in
theorem bank {i j σ τ r} (use : Execution.Fired T ex i r σ) (visa : Execution.Fired T ex j R[39] τ)
    (entry : ⟨"IssuingBank",true,[freshTerm "PAN",.var ⟨"Bank",.pub⟩]⟩ ∈ r.premises)
    (id : cls (fr σ "PAN") = cls (fr τ "PAN")) : cls (pub σ "Bank") = cls (pub τ "Bank") := by
  obtain ⟨ep,he,ρ,k,_,created,same⟩ := use.origin valid _ entry
  change ep ∈ [(R[12],R[12].conclusions[3]),(R[39],R[39].conclusions[5])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact (distinctCards valid created visa ((Option.some.inj (col (congrArg Fact.args same) 0)).trans id)).elim
  · have eq := created.sameAllocation visa valid (cleanFresh _) ((Option.some.inj (col (congrArg Fact.args same) 0)).trans id)
      (List.mem_map_of_mem (f := Fact.inst E ρ) (List.getElem_mem (n := 0) (by decide)))
      (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (n := 0) (by decide)))
    have fields := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[5]?.bind fun f => f.args[1]?) eq
    exact (Option.some.inj (col (congrArg Fact.args same) 1)).symm.trans (Option.some.inj fields)

end Visa_DDA_Low_Fix.CardAccount

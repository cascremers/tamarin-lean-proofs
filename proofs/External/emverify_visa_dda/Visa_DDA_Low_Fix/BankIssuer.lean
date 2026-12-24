import External.emverify_visa_dda.Visa_DDA_Low_Fix.TerminalAgreement

namespace Visa_DDA_Low_Fix.BankIssuer
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates TerminalFlow BankPath
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def Assigned (ex : m.Exe) (bank ca : m.Q) := ∃ i σ, Execution.Fired T ex i R[6] σ ∧
  cls (pub σ "Bank") = bank ∧ cls (pub σ "CA") = ca

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem issued {i r σ} (use : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (label : p.name = "IssuingCA") : Assigned ex (atCol (p.inst E σ) 0) (atCol (p.inst E σ) 1) := by
  obtain ⟨ep,he,τ,j,_,registered,same⟩ := use.origin valid p mem
  rw [label] at he
  change ep ∈ [(R[6],R[6].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  rw [← same]
  exact ⟨_,_,registered,rfl,rfl⟩

include valid in
private theorem cvm {i r σ} (use : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (label : p.name = "Terminal_Ready_For_CVM_Visa") : Assigned ex (atCol (p.inst E σ) 5) (atCol (p.inst E σ) 4) := by
  obtain ⟨ep,he,τ,j,_,read,same⟩ := use.origin valid p mem
  rw [label] at he
  change ep ∈ [(R[47],R[47].conclusions[0]),(R[48],R[48].conclusions[0])] at he
  rw [← same]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ep,he,ρ,k,_,enroll,eq⟩ := read.origin valid R[47].premises[3] (List.getElem_mem ..)
    change ep ∈ [(R[6],R[6].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    have fields := congrArg Fact.args eq
    exact ⟨k,ρ,enroll,Option.some.inj (col fields 0),
      (splitPair (splitPair (splitPair (splitPair (Option.some.inj (col fields 1))).1).2).2).2⟩
  · exact issued valid read R[48].premises[2] (List.getElem_mem ..) rfl

include valid in
theorem terminal {i σ} (send : Execution.Fired T ex i R[52] σ) : Assigned ex (cls (pub σ "Bank")) (cls (pub σ "CA")) := by
  obtain ⟨ep,he,τ,j,_,stage,same⟩ := send.origin valid R[52].premises[0] (List.getElem_mem ..)
  change Assigned ex (atCol (R[52].premises[0].inst E σ) 5) (atCol (R[52].premises[0].inst E σ) 4)
  rw [← same]
  change ep ∈ [(R[49],R[49].conclusions[0]),(R[50],R[50].conclusions[0]),(R[51],R[51].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact cvm valid stage R[49].premises[0] (List.getElem_mem ..) rfl
  · exact cvm valid stage R[50].premises[0] (List.getElem_mem ..) rfl
  · exact cvm valid stage R[51].premises[0] (List.getElem_mem ..) rfl

include valid in
/-- The source Once restriction gives each bank one enrollment and therefore one issuing CA. -/
theorem unique (adm : T.IsAdmissibleTrace ex.trace) {bank a b} (one : Assigned ex bank a) (two : Assigned ex bank b) : a = b := by
  obtain ⟨i,σ,f,rfl,rfl⟩ := one
  obtain ⟨j,τ,g,eq,rfl⟩ := two
  let base : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨base.subst,fun _ => 0⟩
  have law := adm.2 once.deep (List.getElem_mem (l := T.restrictions) (n := 2) (by decide)) θ base.sorted
  have h : ex.trace.actionOccursAt (row "Once" [cls (pub τ "Bank")]) ((j+1 : Nat) : Rat) :=
    (g.firingAt valid).action R[6].actions[0] (List.getElem_mem ..)
  rw [eq] at h
  have time : ((i+1 : Nat) : Rat) = ((j+1 : Nat) : Rat) := law (pub σ "Bank")
    (T.built_term (by intro h; contradiction) f.sorted (.var ⟨"Bank",.pub⟩) rfl) _ _
    ⟨(f.firingAt valid).action R[6].actions[0] (List.getElem_mem ..),h⟩
  have sameNat : i+1 = j+1 := by exact_mod_cast time
  obtain rfl : i = j := by omega
  have field := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[2]?.bind fun fact => fact.args[1]?) (f.same.symm.trans g.same)
  exact Option.some.inj field

end
end Visa_DDA_Low_Fix.BankIssuer

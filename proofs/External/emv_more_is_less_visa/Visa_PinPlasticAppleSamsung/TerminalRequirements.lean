import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.CardAccounts
namespace Visa_PinPlasticAppleSamsung.TerminalRequirements
open Tamarin.Semantics GroundExecution CardAccounts
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- A high amount presented alongside the terminal qualifier for no verification. -/
def Inconsistent (pd : Q) : Prop :=
  ∃ ttq amount nonce mode : M, pd = cls (pair ttq (pair amount nonce)) ∧
    cls amount = cls (lit "amount_high") ∧ cls ttq = cls (pair (lit "no_cvm_req") mode)

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)

include adm in
theorem different {i x} (s : String) (seen : ex.trace.actionOccursAt (row "Neq" [x,cls (lit s)]) i) : x ≠ cls (lit s) := by
  rintro rfl
  let b : GroundBindings T.sig := {}
  exact adm.2 Visa_PinPlasticAppleSamsung.not_equal.deep (List.getElem_mem (l := T.restrictions) (n := 1) (by decide)) ⟨b.subst,fun _ => 0⟩ b.sorted (lit s) (.pub _) i seen

include valid adm in
private theorem running {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "Terminal_Running_Visa")
    {pd} (field : (p.inst E σ).args[1]? = some pd) : ¬ Inconsistent pd := by
  obtain ⟨ep,he,τ,j,_,step,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[14],R[14].conclusions[1]),(R[15],R[15].conclusions[1]),(R[16],R[16].conclusions[1]),(R[17],R[17].conclusions[1])] at he
  rintro ⟨ttq,amount,nonce,mode,pdol,high,flag⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals have data := (Option.some.inj ((col eq 1).trans field)).trans pdol
  · exact distinctFreeMessages (lit "cvm_req") (lit "no_cvm_req") (by decide) (by decide) (by decide)
      (parts ((parts data).1.trans flag)).1
  · exact different adm "amount_high" ((step.firingAt valid).action R[15].actions[3] (List.getElem_mem ..)) ((parts (parts data).2).1.trans high)
  · exact distinctFreeMessages (lit "cvm_req") (lit "no_cvm_req") (by decide) (by decide) (by decide)
      (parts ((parts data).1.trans flag)).1
  · exact distinctFreeMessages (lit "amount_low") (lit "amount_high") (by decide) (by decide) (by decide) ((parts (parts data).2).1.trans high)

include valid in
theorem fromRunning (P : Q → Prop)
    (establish : ∀ {i r σ}, Execution.Fired T ex i r σ → ∀ p : Fact TheoryTerm,
      p ∈ r.premises → p.name = "Terminal_Running_Visa" → ∀ {pd}, (p.inst E σ).args[1]? = some pd → P pd)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "Recv") {pd tail : M}
    (packet : (p.inst E σ).args[3]? = some (cls (pair pd tail))) : P (cls pd) := by
  obtain ⟨ep,he,τ,_,_,network,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[0],R[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,ρ,_,_,send,link⟩ := network.origin valid R[0].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[25],R[25].conclusions[0]),(R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0]),(R[33],R[33].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals have data := Option.some.inj ((col link 3).trans ((col eq 3).trans packet))
  · exact establish send R[25].premises[2] (List.getElem_mem ..) rfl (congrArg some (parts data).1)
  · exact establish send R[29].premises[3] (List.getElem_mem ..) rfl (congrArg some (parts data).1)
  · exact establish send R[30].premises[2] (List.getElem_mem ..) rfl (congrArg some (parts data).1)
  · obtain ⟨ep,he,μ,_,_,check,link⟩ := send.origin valid R[33].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[31],R[31].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact establish check R[31].premises[1] (List.getElem_mem ..) rfl
      ((col link 1).trans (congrArg some (parts data).1))
include valid adm in
theorem received {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "Recv") {pd tail : M}
    (packet : (p.inst E σ).args[3]? = some (cls (pair pd tail))) : ¬ Inconsistent (cls pd) :=
  fromRunning valid (fun x => ¬ Inconsistent x) (fun f => running valid adm f) fire p mem name packet

end Visa_PinPlasticAppleSamsung.TerminalRequirements

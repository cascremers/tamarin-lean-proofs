import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.PlasticCryptogram
namespace Visa_PinPlasticAppleSamsung.plastic_high_accepted_by_bank
open Tamarin.Semantics GroundExecution CardAccounts CardMasterKey CardCryptograms PlasticCryptogram ConstructorOccurrence Exposure
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
private def children : TheoryTerm → List TheoryTerm | .app _ xs => xs | _ => []
private abbrev bankAC := children R[34].actions[2].args[0]

theorem refutation : ¬ Visa_PinPlasticAppleSamsung.plastic_high_accepted_by_bank := by
  classical
  rintro ⟨tr,adm,claim⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  let b : GroundBindings T.sig := {}
  obtain ⟨aid,_,track,_,ac,_,k,j,registered,accepted,clean⟩ := claim ⟨b.subst,fun _ => 0⟩ b.sorted
  obtain ⟨ep,he,owner,oi,creation,_,ownerEq⟩ := Execution.fired_of_action valid registered
  change ep ∈ [(R[5],R[5].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have reg : Issued ex owner := ⟨oi,creation⟩
  have plastic : cls (v owner "DeviceType") = cls (lit "Plastic") := Option.some.inj (col ownerEq 0)
  have account : cls (fr owner "Track2") = cls track := Option.some.inj (col ownerEq 2)
  have quiet : Quiet ex (cls (fr owner "Track2")) := by
    rw [account]
    exact clean
  obtain ⟨ep,he,σ,i,fire,_,bankEq⟩ := Execution.fired_of_action valid accepted
  change ep ∈ [(R[34],R[34].actions[2]),(R[35],R[35].actions[2])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    obtain ⟨ρ,other,link⟩ := device valid fire R[34].premises[1] (by first | exact List.getElem_mem (l := R[34].premises) (n := 1) (by decide) | exact List.getElem_mem (l := R[35].premises) (n := 1) (by decide)) rfl
    have bankAccount : cls (v σ "Track2") = cls track := Option.some.inj (col bankEq 1)
    have same := sameCard valid other reg (Or.inr ((Option.some.inj (col link 2)).trans (bankAccount.trans account.symm)))
    have key : cls (v σ "KM") = cls (fr owner "KM") := Option.some.inj ((col link 4).symm.trans (col same 4))
    have high : cls (v σ "amount") = cls (lit "amount_high") := Option.some.inj (col bankEq 2)
  · let p := R[34].premises[0]
    have dirty := dirtyAt (macLaws (exactArgs [cls (ks (v σ "ATC") (v σ "KM")),cls (body σ)])) cols
      (p := p) (t := p.args[3]) (σ := σ) (args := bankAC) (by decide +kernel) (by decide +kernel) (decide_eq_true rfl)
    have flag := qualifier valid adm reg plastic quiet fire key p (List.getElem_mem ..) dirty
    exact TerminalRequirements.received valid adm fire p (List.getElem_mem ..) rfl (pd := pdol σ)
      (tail := ((children p.args[3])[1]).inst σ) rfl ⟨_,_,_,_,rfl,high,flag⟩
  · let p := R[35].premises[0]
    have dirty := dirtyAt (macLaws (exactArgs [cls (ks (v σ "ATC") (v σ "KM")),cls (body σ)])) cols
      (p := p) (t := p.args[3]) (σ := σ) (args := bankAC) (by decide +kernel) (by decide +kernel) (decide_eq_true rfl)
    have flag := qualifier valid adm reg plastic quiet fire key p (List.getElem_mem ..) dirty
    exact TerminalRequirements.received valid adm fire p (List.getElem_mem ..) rfl (pd := pdol σ)
      (tail := ((children p.args[3])[1]).inst σ) rfl ⟨_,_,_,_,rfl,high,flag⟩
#tamarin_check_axioms refutation
end Visa_PinPlasticAppleSamsung.plastic_high_accepted_by_bank

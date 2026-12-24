import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.TransitTerminal
import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.CardCryptograms
namespace Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_fDDA_mode
open Tamarin.Semantics GroundExecution CardAccounts CardCryptograms ConstructorOccurrence
set_option maxHeartbeats 6000000

private def children : TheoryTerm → List TheoryTerm | .app _ xs => xs | _ => []
private abbrev pd (σ : GSubst FV PV) := pair (v σ "TTQ") (pair (v σ "amount") (v σ "UN"))

theorem refutation : ¬ Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_fDDA_mode := by
  rintro ⟨tr,adm,claim⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  let b : GroundBindings T.sig := {}
  obtain ⟨term,_,ac,_,track,_,amount,_,mcc,_,sdad,_,t01,t02,i,k,l,m,poll,_,card,_,_,bank,_,_,_,_,_,_,once⟩ :=
    claim ⟨b.subst,fun _ => 0⟩ b.sorted
  have single : TransitTerminal.Single ex := fun t u x y => once (lit "Create_Terminal") (.pub _) t u ⟨x,y⟩
  have transit := TransitTerminal.transit valid poll
  obtain ⟨ep,he,τ,_,_,_,cardEq⟩ := Execution.fired_of_action valid card
  change ep ∈ [(R[21],R[21].actions[0]),(R[22],R[22].actions[0])] at he
  have plastic : ∃ key a nonce rest : M, cls ac = cls (.app "MAC" [key,pair (pair (pair (lit "no_cvm_req") (lit "notset")) (pair a nonce)) rest]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    all_goals exact ⟨_,_,_,_,(Option.some.inj (col cardEq 0)).symm⟩
  obtain ⟨key,a,nonce,rest,plastic⟩ := plastic
  obtain ⟨ep,he,σ,j,fire,_,bankEq⟩ := Execution.fired_of_action valid bank
  change ep ∈ [(R[34],R[34].actions[2]),(R[35],R[35].actions[2])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · let p := R[34].premises[0]
    obtain ⟨flag,am,un,offline⟩ := TransitTerminal.received valid single transit fire p (List.getElem_mem ..) rfl
      (pd := pd σ) (tail := ((children p.args[3])[1]).inst σ) rfl
    have same := (Option.some.inj (col bankEq 0)).trans plastic
    have fields := application_fields mac [_,_] [_,_] (macLaws _) same
    have qualifier := (parts (parts (Option.some.inj (argCol fields 1))).1).1
    have terminal := (parts offline).1
    exact distinctFreeMessages (lit "onlineOffline") (lit "notset") (by decide) (by decide) (by decide) (parts (terminal.symm.trans qualifier)).2
  · let p := R[35].premises[0]
    obtain ⟨flag,am,un,offline⟩ := TransitTerminal.received valid single transit fire p (List.getElem_mem ..) rfl
      (pd := pd σ) (tail := ((children p.args[3])[1]).inst σ) rfl
    have same := (Option.some.inj (col bankEq 0)).trans plastic
    have fields := application_fields mac [_,_] [_,_] (macLaws _) same
    have qualifier := (parts (parts (Option.some.inj (argCol fields 1))).1).1
    have terminal := (parts offline).1
    exact distinctFreeMessages (lit "onlineOffline") (lit "notset") (by decide) (by decide) (by decide) (parts (terminal.symm.trans qualifier)).2
#tamarin_check_axioms refutation
end Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_fDDA_mode

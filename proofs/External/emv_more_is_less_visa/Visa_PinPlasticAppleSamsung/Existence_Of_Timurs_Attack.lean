import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Trace
import TamarinDyLean.ProtocolProofs.ChannelOrigin

namespace Visa_PinPlasticAppleSamsung.Existence_Of_Timurs_Attack
open Tamarin.Semantics GroundExecution

private abbrev T := Visa_PinPlasticAppleSamsung.deep
private abbrev R := T.rules
private abbrev lit (s : String) : Message := .pub s.toUTF8

/-- Each TTQ event records both terminal qualifiers in a pair. -/
theorem refutation : ¬ Visa_PinPlasticAppleSamsung.Existence_Of_Timurs_Attack := by
  rintro ⟨tr,adm,claim⟩
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,i,j,k,l,m,_,_,tag,_⟩ := claim θ b.sorted
  obtain ⟨ep,he,σ,_,eq⟩ := T.firing_of_action adm.1 tag
  have field := congrArg (fun f : GFact FV PV T.sig.equations => f.args[0]?) eq
  change ep ∈ [(R[14],R[14].actions[1]),(R[15],R[15].actions[1]),
    (R[16],R[16].actions[1]),(R[17],R[17].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact distinctFreeMessages (.app "pair" [lit "cvm_req",lit "onlineOffline"]) (lit "cvm_req")
      (by decide +kernel) rfl (by decide) (Option.some.inj field)
  · exact distinctFreeMessages (.app "pair" [lit "no_cvm_req",lit "onlineOffline"]) (lit "cvm_req")
      (by decide +kernel) rfl (by decide) (Option.some.inj field)
  · exact distinctFreeMessages (.app "pair" [lit "cvm_req",lit "notset"]) (lit "cvm_req")
      (by decide +kernel) rfl (by decide) (Option.some.inj field)
  · exact distinctFreeMessages (.app "pair" [lit "no_cvm_req",lit "notset"]) (lit "cvm_req")
      (by decide +kernel) rfl (by decide) (Option.some.inj field)

#tamarin_check_axioms refutation
end Visa_PinPlasticAppleSamsung.Existence_Of_Timurs_Attack

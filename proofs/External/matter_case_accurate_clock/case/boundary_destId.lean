import TamarinDyLean.ProtocolProofs.ActionArguments
import External.matter_case_accurate_clock.case.DestinationOrigin
import External.matter_case_accurate_clock.case.FabricSecrecy

namespace MatterCASE.boundary_destId
open Tamarin.Semantics Ephemeral FabricKeys DestinationOrigin

theorem proof : MatterCASE.boundary_destId := by
  intro tr adm θ _ node _ fid _ dest _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "R_ValidSigma1" [cls node,cls fid,cls dest]) seen
  change ep ∈ [(R[8],R[8].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  rcases origin valid fire with ⟨τ,j,lt,made,tag,id⟩ | ⟨τ,j,lt,app,key⟩
  · left
    have built := T.built_term (by intro h; contradiction) made.sorted R[7].actions[0].args[0] (by decide)
    refine ⟨_,built,((j+1 : Nat) : Rat),?_,?_⟩
    · have destEq := tag.trans (Option.some.inj (col same 2))
      have idEq := id.trans (Option.some.inj (col same 0))
      change ex.trace.actionOccursAt (row "I_Sent1" [_,cls node,cls dest]) _
      rw [← idEq,← destEq]
      exact (made.firingAt valid).action R[7].actions[0] (List.getElem_mem ..)
    · change ((j+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
  · right
    obtain ⟨ρ,l,registered,regId,regKey⟩ := registration valid fire R[8].premises[2] (List.getElem_mem ..)
      rfl (fid := cls (fresh σ "fid")) (ipk := cls (v σ "ipk")) rfl rfl
    obtain ⟨k,κ,before,leak,id⟩ := FabricSecrecy.beforeKnowledge valid registered app (key.trans regKey.symm)
    refine ⟨((k+1 : Nat) : Rat),?_,?_⟩
    · have idEq := (id.trans regId).trans (Option.some.inj (col same 1))
      change ex.trace.actionOccursAt (row "Leak_IPK" [cls fid]) _
      rw [← idEq]
      exact (leak.firingAt valid).action R[4].actions[0] (List.getElem_mem ..)
    · change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right (Nat.lt_trans before lt) 1

#tamarin_check_axioms proof
end MatterCASE.boundary_destId

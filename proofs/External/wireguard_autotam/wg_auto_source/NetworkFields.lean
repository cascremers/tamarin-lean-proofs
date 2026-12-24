import External.wireguard_autotam.wg_auto_source.StaticDH
import TamarinDyLean.ProtocolProofs.ExposureFlow

namespace Wireguard.NetworkFields
open Tamarin.Semantics StaticDH DHObservation

abbrev cols : Exposure.Columns := [("In",[0]),("InitiatorComputeKeys",[5,9]),
  ("InitiatorGetUserMessage",[5,8,9]),("InitiatorSendUserMessage",[5,9]),
  ("K",[0]),("Out",[0]),("ResponderState1",[4,12,15])]
abbrev input (r : Rule) := r.premises.flatMap (Exposure.select cols)
abbrev output (r : Rule) := (r.conclusions ++ r.actions).flatMap (Exposure.select cols)
abbrev safe (ex : Exe) (f : GFact FV PV E) := ∀ x ∈ Exposure.select cols f, Public (view ex x)
abbrev values (ex : Exe) (σ : GSubst FV PV) (ts : List TheoryTerm) :=
  ∀ t ∈ ts, Public (view ex (cls (t.inst σ)))

theorem inputValues {ex : Exe} {r : Rule} {σ : GSubst FV PV} (pre : ∀ p ∈ r.premises, safe ex (p.inst E σ)) :
    values ex σ (input r) := by
  intro t ht
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp ht
  apply pre p hp
  rw [Exposure.select_inst]
  exact List.mem_map_of_mem mem

theorem outputSafe {ex : Exe} {r : Rule} {σ : GSubst FV PV} (vals : values ex σ (output r)) :
    ∀ p ∈ r.conclusions ++ r.actions, safe ex (p.inst E σ) := by
  intro p hp x hx
  rw [Exposure.select_inst] at hx
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hx
  exact vals t (List.mem_flatMap.mpr ⟨p,hp,mem⟩)

theorem publicShare {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (n : String) :
    Public (view ex (cls (dh g (fvar σ n)))) := by
  obtain ⟨k,value⟩ := fire.sorted ⟨n,.fresh⟩
  change fvar σ n = .fresh k at value
  rw [value]
  exact sharePublic _

theorem publicVar {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (n : String) :
    Public (view ex (cls (σ ⟨n,.pub⟩))) := by
  obtain ⟨k,value⟩ := fire.sorted ⟨n,.pub⟩
  rw [value]
  exact namePublic

end Wireguard.NetworkFields

import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsStages
import TamarinDyLean.ProtocolProofs.ExecutionAgreement

namespace Bluetooth.Contents
open Tamarin.Semantics
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {s : Reading} {ex : Ex}

theorem source (valid : Valid s ex) {i r σ} (fire : Fire s ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (producer : Rule) (q : Fact TheoryTerm)
    (only : s.theory.producers p.name = [(producer,q)]) :
    ∃ j τ, Fire s ex j producer τ ∧ (q.inst E τ).args = (p.inst E σ).args := by
  obtain ⟨ep,found,τ,j,_,step,same⟩ := fire.origin valid p mem
  rw [only] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,step,congrArg (fun f : Row => f.args) same⟩

theorem separate (valid : Valid s ex) {i j r r' σ τ x y}
    (a : Fire s ex i r σ) (b : Fire s ex j r' τ)
    (first : ⟨"Fr",false,[x]⟩ ∈ (r.inst E σ).premises)
    (second : ⟨"Fr",false,[y]⟩ ∈ (r'.inst E τ).premises)
    (apart : r.conclusions.map Fact.name ≠ r'.conclusions.map Fact.name) : x ≠ y := by
  intro eq
  have same := a.sameAllocation b valid (by cases s <;> decide +kernel) eq first second
  have names := congrArg (fun f : GroundRuleInstance FV PV E => f.conclusions.map Fact.name) same
  apply apart
  simpa only [Rule.inst,List.map_map,Function.comp_def,Fact.inst] using names

end
end Bluetooth.Contents

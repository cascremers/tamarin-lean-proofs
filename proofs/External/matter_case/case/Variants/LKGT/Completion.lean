import External.matter_case.case.Variants.LKGT.EphemeralDH
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace MatterCASE.Completion
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures EphemeralDH DHObservation

private theorem freshExponent {ex : Exe} {i j r s σ τ} (left : Execution.Fired T ex i r σ)
    (right : Execution.Fired T ex j s τ) (a b : String) (key : cls (share (fresh σ a)) = cls (share (fresh τ b))) :
    cls (fresh σ a) = cls (fresh τ b) := by
  obtain ⟨n,ln⟩ := left.sorted ⟨a,.fresh⟩
  obtain ⟨m,rm⟩ := right.sorted ⟨b,.fresh⟩
  change fresh σ a = .fresh n at ln
  change fresh τ b = .fresh m at rm
  rw [ln,rm] at key ⊢
  by_cases same : m = n
  · rw [same]
  let obs := algebra (fun k => decide (k = n))
  have bit := congrArg (fun (v : View) => (v []).2 1) (congrArg (obs.onClass (respectsAtoms _)) key)
  change (power publicName (atom (decide (n = n))) []).2 1 = (power publicName (atom (decide (m = n))) []).2 1 at bit
  simp only [decide_true,decide_eq_false same] at bit
  exact False.elim (Bool.noConfusion (show true = false from bit))

theorem uniqueI {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (left : Execution.Fired T ex i R[10] σ) (right : Execution.Fired T ex j R[10] τ)
    (key : cls (share (fresh σ "iEphsK")) = cls (share (fresh τ "iEphsK"))) : i = j := by
  have eq := freshExponent left right _ _ key
  apply IndexedBudget.uniqueConsumption valid [("I_St1",3)] (by decide +kernel) (by decide +kernel)
    (cls (fresh τ "iEphsK")) left.within right.within (p := R[10].premises[0].inst E σ) (q := R[10].premises[0].inst E τ)
  · rw [left.same]
    exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem ..)
  · rw [right.same]
    exact List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem ..)
  · rfl
  · rfl
  · exact congrArg some eq
  · rfl

theorem uniqueR {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (left : Execution.Fired T ex i R[11] σ) (right : Execution.Fired T ex j R[11] τ)
    (key : cls (share (fresh σ "rEphsK")) = cls (share (fresh τ "rEphsK"))) : i = j := by
  have eq := freshExponent left right _ _ key
  apply IndexedBudget.uniqueConsumption valid [("R_St1",2)] (by decide +kernel) (by decide +kernel)
    (cls (fresh τ "rEphsK")) left.within right.within (p := R[11].premises[0].inst E σ) (q := R[11].premises[0].inst E τ)
  · rw [left.same]
    exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem ..)
  · rw [right.same]
    exact List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem ..)
  · rfl
  · rfl
  · exact congrArg some eq
  · rfl

end MatterCASE.Completion

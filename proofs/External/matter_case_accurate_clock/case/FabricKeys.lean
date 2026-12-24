import External.matter_case_accurate_clock.case.Ephemeral
import TamarinDyLean.ProtocolProofs.ExecutionAgreement
import TamarinDyLean.ProtocolProofs.ExposureBefore

namespace MatterCASE.FabricKeys
open Tamarin.Semantics Exposure Ephemeral

abbrev R := T.rules
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev M := Msg FV PV
abbrev v (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev fresh (σ : GSubst FV PV) (s : String) := σ ⟨s,.fresh⟩

theorem col {a b : GFact FV PV E} (eq : a = b) (i : Nat) : a.args[i]? = b.args[i]? :=
  congrArg (fun f : GFact FV PV E => f.args[i]?) eq

variable {ex : Execution FV PV E}

theorem registration (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Fabric")
    {fid ipk : Q} (idField : (p.inst E σ).args[0]? = some fid) (keyField : (p.inst E σ).args[2]? = some ipk) :
    ∃ τ j, Execution.Fired T ex j R[0] τ ∧ cls (fresh τ "fid") = fid ∧ cls (fresh τ "ipk") = ipk := by
  obtain ⟨ep,he,τ,j,_,registered,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[0],R[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,j,registered,Option.some.inj ((col eq 0).trans idField),Option.some.inj ((col eq 2).trans keyField)⟩

theorem sameFabric (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (first : Execution.Fired T ex i R[0] σ) (second : Execution.Fired T ex j R[0] τ)
    (key : cls (fresh σ "ipk") = cls (fresh τ "ipk")) : cls (fresh σ "fid") = cls (fresh τ "fid") := by
  have eq := first.sameAllocation second valid (by decide +kernel) key
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[0].premises) (n := 2) (by decide)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[0].premises) (n := 2) (by decide)))
  have id := congrArg (fun g : GroundRuleInstance FV PV E => g.actions[0]?.bind (fun f => f.args[0]?)) eq
  exact Option.some.inj id

end MatterCASE.FabricKeys

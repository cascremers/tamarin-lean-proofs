import External.wireguard_autotam.wg_auto_source.Trace
import TamarinDyLean.ProtocolProofs.DHObservation
import TamarinDyLean.ProtocolProofs.AllocationConclusion

namespace Wireguard.StaticDH
set_option maxHeartbeats 1500000
open Tamarin.Semantics DHObservation
open scoped Classical

abbrev T := Wireguard.deep
abbrev E := T.sig.equations
abbrev R := T.rules
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev M := Msg FV PV
abbrev Q := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
abbrev g : M := .pub "g".toUTF8
abbrev dh (x y : M) : M := .app "exp" [x,y]
abbrev fvar (σ : GSubst FV PV) (s : String) := σ ⟨s,.fresh⟩
abbrev v (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩

def Leaked (ex : Exe) (pk : Q) := ∃ i, ex.trace.actionOccursAt (row "Leak" [pk]) i

noncomputable def selected (ex : Exe) (n : FV) : Bool := by
  classical
  exact decide (Execution.AllocatedWith ex "DHLtk" (cls (.fresh n)) ∧ ¬ Leaked ex (cls (dh g (.fresh n))))

theorem respects (ex : Exe) : (model (selected ex)).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4]] ++ dhBasis at he
  simp only [dhBasis,acEqs,dhIdentities,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact mulAssoc ..
  · exact mulComm ..
  · exact powerPower ..
  · exact powerZero ..
  · exact mulZero ..
  · exact mulInv ..
  · rfl

noncomputable abbrev view (ex : Exe) := (model (selected ex)).onClass (respects ex)

theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

theorem col {a b : GFact FV PV E} (eq : a = b) (i : Nat) : a.args[i]? = b.args[i]? :=
  congrArg (fun f : GFact FV PV E => f.args[i]?) eq

theorem registered {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (made : Execution.Fired T ex i R[0] σ) {n : FV} (value : fvar σ "dh_ltk" = .fresh n)
    (unexposed : ¬ Leaked ex (cls (dh g (.fresh n)))) : selected ex n = true := by
  classical
  apply decide_eq_true
  refine ⟨?_,unexposed⟩
  have allocated : row "Fr" [cls (fvar σ "dh_ltk")] ∈ (R[0].inst E σ).premises :=
    List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[0].premises) (n := 0) (by decide))
  rw [value] at allocated
  exact (made.allocatedWith_iff valid clean allocated _).mpr ⟨R[0].conclusions[1],List.getElem_mem ..,rfl⟩

theorem freshPublic {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (z : Var) (sort : z.sort = .fresh) (prem : ⟨"Fr",false,[.var z]⟩ ∈ r.premises)
    (other : r.conclusions.all (·.name != "DHLtk") = true) : Public (view ex (cls (σ z))) := by
  obtain ⟨n,value⟩ := sort ▸ fire.sorted z
  have actual : row "Fr" [cls (σ z)] ∈ (r.inst E σ).premises := List.mem_map_of_mem (f := Fact.inst E σ) prem
  change σ z = .fresh n at value
  rw [value] at actual ⊢
  have h : selected ex n = false := by
    apply decide_eq_false
    rintro ⟨allocated,_⟩
    obtain ⟨c,hc,cn⟩ := (fire.allocatedWith_iff valid clean actual _).mp allocated
    exact bne_iff_ne.mp (List.all_eq_true.mp other c hc) cn
  change Public (atom (selected ex n))
  rw [h]
  exact atomPublic

theorem revealedPublic {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[1] σ) : Public (view ex (cls (fvar σ "dh_ltk"))) := by
  obtain ⟨n,value⟩ := fire.sorted ⟨"dh_ltk",.fresh⟩
  change fvar σ "dh_ltk" = .fresh n at value
  have leak := (fire.firingAt valid).action R[1].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Leak" [cls (dh g (fvar σ "dh_ltk"))]) _ at leak
  rw [value] at leak ⊢
  have h : selected ex n = false := decide_eq_false (fun p => p.2 ⟨_,leak⟩)
  change Public (atom (selected ex n))
  rw [h]
  exact atomPublic

end Wireguard.StaticDH

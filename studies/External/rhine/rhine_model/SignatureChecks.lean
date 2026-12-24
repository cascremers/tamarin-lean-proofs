import External.rhine.rhine_model.Trace
import TamarinDyLean.ProtocolProofs.ConstructorAlgebra
import TamarinDyLean.ProtocolProofs.FiringInduction
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace RHINE_Protocol_NSDI23_Revision.SignatureChecks
open Tamarin.Semantics GroundExecution
abbrev T := RHINE_Protocol_NSDI23_Revision.deep
abbrev R := T.rules
abbrev E := T.sig.equations
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev Q := MsgE FV PV E
abbrev row (n : String) (xs : List Q) : GFact FV PV E := ⟨n,false,xs⟩

/-- Retain all signature and key constructors and collapse the multiset
operation. Both AC axioms then hold independently of signature checking. -/
def model : EquationModel FV PV Message :=
  ⟨.fresh,.pub,fun f xs => if f.text == "union" then .app "union" [] else signingApp f xs⟩
theorem respects : model.Respects E := by
  intro e he θ
  change e ∈ [E[0],E[1],E[2],E[3],E[4]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | change (if _ then _ else _) = _; simp; rfl

variable {tr : Trace FV PV E}

theorem checkedClass {t r σ} (adm : T.IsAdmissibleTrace tr) (fire : FiringAt T tr t r σ)
    (action : Fact TheoryTerm) (mem : action ∈ r.actions) (x y : TheoryTerm)
    (hx : x.declared T.sig = true) (hy : y.declared T.sig = true)
    (shape : action = ⟨"Eq",false,[x,y]⟩) : cls (x.inst σ) = cls (y.inst σ) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 Equality.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ b.sorted
  have seen := fire.action action mem
  rw [shape] at seen
  exact Msg.cls_eq_iff.mpr (eq _ (T.built_term (by intro h; contradiction) fire.sorted x hx)
    _ (T.built_term (by intro h; contradiction) fire.sorted y hy) t seen)

theorem checked {t r σ} (adm : T.IsAdmissibleTrace tr) (fire : FiringAt T tr t r σ)
    (action : Fact TheoryTerm) (mem : action ∈ r.actions) (x y : TheoryTerm)
    (hx : x.declared T.sig = true) (hy : y.declared T.sig = true)
    (shape : action = ⟨"Eq",false,[x,y]⟩) : model.eval (x.inst σ) = model.eval (y.inst σ) :=
  model.sound respects (Msg.cls_eq_iff.mp (checkedClass adm fire action mem x y hx hy shape))

theorem acceptanceKey (adm : T.IsAdmissibleTrace tr) {t e z user name key ca l1 l2}
    (seen : tr.actionOccursAt (row "UserAcceptAnswer" [e,z,user,name,key,ca,l1,l2]) t) :
    ∃ k, model.onClass respects key = .app "pk" [k] := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[42],R[42].actions[15])] at he
  obtain rfl := List.mem_singleton.mp he
  have yes := checked adm fire R[42].actions[7] (List.getElem_mem ..)
    R[42].actions[7].args[0] R[42].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  have fmt := signingApp_verified _ _ _ yes
  obtain ⟨k,_,v⟩ := fmt
  have same : cls (σ ⟨"zpk",.msg⟩) = key := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
  exact ⟨k,same ▸ v⟩

theorem updateKey (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t e z user old key ca l1 l2}
    (seen : tr.actionOccursAt (row "ChildZoneUpdated" [e,z,user,old,key,ca,l1,l2]) t) :
    ∃ n, model.onClass respects key = .fresh n := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[32],R[32].actions[6])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨n,value⟩ := fire.sorted ⟨"zskC_New",.fresh⟩
  have same : cls (σ ⟨"zskC_New",.fresh⟩) = key := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
  change σ ⟨"zskC_New",.fresh⟩ = .fresh n at value
  rw [← same,value]
  exact ⟨n,rfl⟩

end RHINE_Protocol_NSDI23_Revision.SignatureChecks

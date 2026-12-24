import External.lb_rcppa.lbrcppa02.Reachability
import TamarinDyLean.ProtocolProofs.ProjectionFlow

namespace LB_RCPPA.SessionKey
open Tamarin.Semantics GroundExecution Exposure

abbrev T := LB_RCPPA.deep
abbrev E := T.sig.equations
abbrev R := T.rules
abbrev Q := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev Exe := Execution FV PV E
abbrev row (n : String) (xs : List Q) : GFact FV PV E := ⟨n,false,xs⟩

/-- Follow the second noise operand into the generated key. Hashing a pair
projects its first field, exposing the key required by the period check. -/
def operations (f : Tamarin.Semantics.FunctionSymbolName) : Op :=
  match f.text with
  | "pair" => .pair
  | "fst" | "h" => .left
  | "snd" => .right
  | "add" => .second
  | "senc" | "sdec" | "sample_gaussian" | "MSB" => .first
  | _ => .opaque

noncomputable abbrev atoms (ex : Exe) := ProjectionFlow.allocated ex "VehicleKeyGen"
noncomputable abbrev alg (ex : Exe) := ProjectionFlow.algebra operations (atoms ex)

theorem respects (ex : Exe) : (alg ex).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def cols : Columns := [("In",[0]), ("K",[0]), ("ML",[2, 3, 4]), ("Out",[0]), ("RSU_Keys",[1]), ("RSU_PubKey",[2]), ("RTA_PubParams",[1, 2]), ("RTA_Wait_Response",[1, 2]), ("Secure",[0, 3]), ("V_Auth_Key",[0]), ("V_KE_Keys",[2, 3]), ("V_Reauth_Wait",[0]), ("Vehicle_Sig_Partial",[0]), ("Vehicle_Wait",[0])]
private theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel
private theorem checked : (T.protocolAndDeductionRules ++ [freshRule]).all
    (ProjectionFlow.check operations cols (independent "VehicleKeyGen")) = true := by decide +kernel

/-- The inferred network fields never contain a marked vehicle allocation. -/
private theorem inputClear {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[12] σ) :
    (alg ex).eval (σ ⟨"omega",.msg⟩) = clear := by
  have inv := fire.premise_invariant valid (ProjectionFlow.Safe (respects ex) cols) (by
    intro k r θ firing hr pre p hp
    exact ProjectionFlow.preserves (T := T) (respects ex) cols firing.sorted _ (List.all_eq_true.mp checked r hr)
      (ProjectionFlow.independent_clear valid firing clean operations "VehicleKeyGen") pre p hp)
    R[12].premises[3] (List.getElem_mem ..)
  exact inv (cls (σ ⟨"omega",.msg⟩)) (List.mem_singleton_self _)

private theorem keyMarked {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[12] σ) :
    (alg ex).eval (σ ⟨"ki",.msg⟩) [] = true := by
  classical
  obtain ⟨ep,he,τ,j,_,give,eq⟩ := fire.origin valid R[12].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[10],R[10].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have xs := congrArg (fun f : GFact FV PV E => f.args) eq
  have same := (List.cons.inj (List.cons.inj (List.cons.inj xs).2).2).1
  have mark := congrArg ((alg ex).onClass (respects ex)) same
  change (alg ex).eval (τ ⟨"rand2",.fresh⟩) = (alg ex).eval (σ ⟨"ki",.msg⟩) at mark
  rw [← mark]
  obtain ⟨n,val⟩ := give.sorted ⟨"rand2",.fresh⟩
  have prem : ⟨"Fr",false,[cls (τ ⟨"rand2",.fresh⟩)]⟩ ∈ (R[10].inst E τ).premises :=
    List.getElem_mem (l := (R[10].inst E τ).premises) (n := 7) (by change 7 < 8; decide)
  have used := (give.allocated_iff valid clean prem "VehicleKeyGen").mpr ⟨R[10].actions[0],List.getElem_mem ..,rfl⟩
  rw [val] at used ⊢
  exact decide_eq_true used

theorem noSession {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    {t : Rat} {args : List Q} (seen : tr.actionOccursAt (row "CreateSession" args) t) : False := by
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,_,_⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[12],R[12].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have f := fire.firingAt valid
  have eqAction := f.action R[12].actions[0] (List.getElem_mem ..)
  let a := R[12].actions[0].args[0]
  let b := R[12].actions[0].args[1]
  let base : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨base.subst,fun _ => 0⟩
  have law := adm.2 LB_RCPPA.equality_check.deep (List.getElem_mem (l := T.restrictions) (n := 6) (by decide))
  have eq := law θ base.sorted (a.inst σ) (T.built_term (by intro h; contradiction) f.sorted a (by decide +kernel))
    (b.inst σ) (T.built_term (by intro h; contradiction) f.sorted b (by decide +kernel)) _ eqAction
  have image := (alg ex).sound (respects ex) (show EqE E (a.inst σ) (b.inst σ) from eq)
  change (fun p => (alg ex).eval (σ ⟨"omega",.msg⟩) (true :: p)) = (alg ex).eval (σ ⟨"ki",.msg⟩) at image
  have bit := congrFun image []
  rw [inputClear valid fire,keyMarked valid fire] at bit
  exact Bool.noConfusion bit

end LB_RCPPA.SessionKey

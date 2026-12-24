import TamarinDyLean.ProtocolProofs.GroundBindings
import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.stateverif_left_right.ReplayModel
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.ExecutionAgreement
import TamarinDyLean.ProtocolProofs.SealedExposure
import TamarinDyLean.Replay.Kernel

namespace StatVerif_Security_Device.Device
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev T := StatVerif_Security_Device.deep
abbrev E := T.sig.equations
abbrev R := T.rules
abbrev C := MsgE FV PV E
abbrev M := Msg FV PV
abbrev F := GFact FV PV E
abbrev S := GSubst FV PV
abbrev X := Execution FV PV E
abbrev Valid (ex : X) := ex.Valid T.sig T.protocolAndDeductionRules
abbrev Fire (ex : X) := Execution.Fired T ex
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev v (σ : S) (x : String) := σ ⟨x,.msg⟩
abbrev q (σ : S) (x : String) := cls (v σ x)
abbrev lock (σ : S) := cls (σ ⟨"lock10",.fresh⟩)
abbrev row (name : String) (xs : List C) : F := ⟨name,false,xs⟩
abbrev time (i : Nat) : Rat := ↑(i+1 : Nat)
abbrev Occ (ex : X) (name : String) (xs : List C) (t : Rat) :=
  ex.trace.actionOccursAt (row name xs) t
abbrev Admits (ex : X) := T.Admits ex.trace

theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true :=
  by decide +kernel

variable {ex : X} {i j : Nat} {σ τ : S} {r : Rule} (valid : Valid ex)
include valid

/-- Recover a previous step from the unique producer of a state predicate. -/
theorem prev (f : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (rr : Rule) (c : Fact TheoryTerm) (onlyOne : T.producers p.name = [(rr,c)]) :
    ∃ j τ, j < i ∧ Fire ex j rr τ ∧ (c.inst E τ).args = (p.inst E σ).args := by
  obtain ⟨ep,found,τ,j,lt,g,same⟩ := f.origin valid p mem
  rw [onlyOne] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,lt,g,congrArg Fact.args same⟩

/-- A fresh name consumed to create a linear state can fund at most one
subsequent consumption of that state. -/
theorem cell_unique (f : Fire ex i R[4] σ) (g : Fire ex j R[4] τ)
    (same : q σ "sk" = q τ "sk") : i = j := by
  have single : LinearStages.Single (T := T) ex "State_11" (fun xs => xs[0]? = some (q σ "sk")) := by
    refine LinearStages.transfer (T := T) valid (LinearStages.fresh (T := T) valid clean (q σ "sk")) ?_
    intro ep found i ρ step h
    change ep ∈ [(R[3],R[3].conclusions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    exact ⟨by decide +kernel,R[3].premises[1],.tail _ (.head _),rfl,rfl,
      congrArg (fun z => [z]) (Option.some.inj h)⟩
  exact LinearStages.unique single f g (p := R[4].premises[0]) (q := R[4].premises[0])
    (.head _) (.head _) rfl rfl rfl rfl rfl (congrArg some same.symm)

theorem initial_unique (f : Fire ex i R[5] σ) (g : Fire ex j R[5] τ)
    (same : q σ "s" = q τ "s") : i = j := by
  have single : LinearStages.Single (T := T) ex "State_111" (fun xs => xs[0]? = some (q σ "s")) := by
    refine LinearStages.transfer (T := T) valid (LinearStages.fresh (T := T) valid clean (q σ "s")) ?_
    intro ep found i ρ step h
    change ep ∈ [(R[4],R[4].conclusions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    exact ⟨by decide +kernel,R[4].premises[1],.tail _ (.head _),rfl,rfl,
      congrArg (fun z => [z]) (Option.some.inj h)⟩
  exact LinearStages.unique single f g (p := R[5].premises[0]) (q := R[5].premises[0])
    (.head _) (.head _) rfl rfl rfl rfl rfl (congrArg some same.symm)

theorem request_unique (f : Fire ex i R[14] σ) (g : Fire ex j R[14] τ)
    (same : lock σ = lock τ) : i = j := by
  have single : LinearStages.Single (T := T) ex "State_111111211" (fun xs => xs[0]? = some (lock σ)) := by
    refine LinearStages.transfer (T := T) valid (LinearStages.fresh (T := T) valid clean (lock σ)) ?_
    intro ep found i ρ step h
    change ep ∈ [(R[13],R[13].conclusions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    exact ⟨by decide +kernel,R[13].premises[1],.tail _ (.head _),rfl,rfl,
      congrArg (fun z => [z]) (Option.some.inj h)⟩
  exact LinearStages.unique single f g (p := R[14].premises[0]) (q := R[14].premises[0])
    (.head _) (.head _) rfl rfl rfl rfl rfl (congrArg some same.symm)

theorem cell_of_key (f : Fire ex i R[4] σ) (g : Fire ex j R[4] τ)
    (same : q σ "sk" = q τ "sk") : q σ "s" = q τ "s" := by
  obtain rfl := cell_unique valid f g same
  have eq := f.same.symm.trans g.same
  have fields := congrArg (fun w : GroundRuleInstance FV PV E => w.conclusions) eq
  have data := (List.cons.inj fields).1
  exact Option.some.inj (congrArg (fun a : F => a.args[0]?) data)

theorem request_of_lock (f : Fire ex i R[14] σ) (g : Fire ex j R[14] τ)
    (same : lock σ = lock τ) : q σ "req" = q τ "req" := by
  obtain rfl := request_unique valid f g same
  have eq := f.same.symm.trans g.same
  have fields := congrArg (fun w : GroundRuleInstance FV PV E => w.conclusions) eq
  have data := (List.cons.inj fields).1
  exact Option.some.inj (congrArg (fun a : F => a.args[1]?) data)

omit valid

def literalModel : EquationModel FV PV (List Bool → Nat) where
  fresh _ := fun _ => 0
  pub p := fun _ => if p = "init".toUTF8 then 0 else p.size
  app f xs := match f.text,xs with
    | "pair",[a,b] => fun | [] => 0 | false::p => a p | true::p => b p
    | "fst",[a] => fun p => a (false::p)
    | "snd",[a] => fun p => a (true::p)
    | _,a::_ => a
    | _,_ => fun _ => 0

theorem literal_ok : literalModel.Respects E := by
  intro e he ρ
  change e ∈ [E[0],E[1],E[2],E[3],E[4]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem left_right : cls (lit "left") ≠ cls (lit "right") := by
  intro h
  have bad : 4 = 5 := congrFun (literalModel.sound literal_ok (Msg.cls_eq_iff.mp h)) []
  contradiction

def side (right : Bool) : M := if right then lit "right" else lit "left"

theorem not_init (b : Bool) : cls (side b) ≠ cls (lit "init") := by
  intro h
  have bad := congrFun (literalModel.sound literal_ok (Msg.cls_eq_iff.mp h)) []
  cases b
  · exact (by decide : 4 ≠ 0) bad
  · exact (by decide : 5 ≠ 0) bad

def blank : GroundExecution.GroundBindings T.sig := {}
def env : Valuation FV PV := ⟨blank.subst,fun _ => 0⟩
theorem sorted : env.RespectsSorts T.sig := blank.sorted

theorem pred (adm : Admits ex) {t : Rat} {x y : M} (hx : x.Built T.sig) (hy : y.Built T.sig)
    (event : Occ ex "Pred_eq" [cls x,cls y] t) : cls x = cls y :=
  Msg.cls_eq_iff.mpr (adm T.restrictions[2] (List.getElem_mem ..) env sorted t x hx y hy event)

theorem side_built (b : Bool) : (side b).Built T.sig := by cases b <;> exact .pub _

def Ins (ex : X) (s a : C) (t : Rat) := Occ ex "Insert" [s,a] t

theorem lookup (adm : Admits ex) {t : Rat} {s a : M} (hs : s.Built T.sig) (ha : a.Built T.sig)
    (event : Occ ex "IsIn" [cls s,cls a] t) :
    ∃ u, Ins ex (cls s) (cls a) u ∧ u < t ∧
      ∀ w y, (y : M).Built T.sig → Ins ex (cls s) (cls y) w → w < u ∨ w = u ∨ t < w := by
  obtain ⟨u,h,lt,_,last⟩ := adm T.restrictions[0] (List.getElem_mem ..) env sorted s hs a ha t event
  exact ⟨u,h,lt,last⟩

end StatVerif_Security_Device.Device

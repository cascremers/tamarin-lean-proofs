import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsContents
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecNC.BluetoothBredrSecNCSecNCNumericProofs
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiSecOOBo.ReplayModel
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBoSecOOBi.ReplayModel

/-! A protected HMAC or ciphertext received by a participant must
originate at a protocol output. This argument uses the entire deduction
system of the four BR/EDR configurations, including all public functions.
-/

namespace Bluetooth.Contents
open Tamarin.Semantics Exposure
open Classical
noncomputable section

inductive Reading where
  | nc | input | output | both

def Reading.source : Reading → Theory
  | .nc => BluetoothClassicPairing_SecNCSecNC.deep
  | .input => BluetoothClassicPairing_SecOOBiSecOOBo.deep
  | .output => BluetoothClassicPairing_SecOOBoSecOOBi.deep
  | .both => reference

abbrev Reading.theory (s : Reading) : Theory := { s.source with sig := reference.sig }
abbrev Ex := Execution FV PV E
abbrev GS := GSubst FV PV
abbrev Row := GFact FV PV E
abbrev rf (i : Nat) (h : i < reference.rules.length := by decide) := reference.rules[i]
abbrev Fire (s : Reading) (ex : Ex) (i : Nat) (r : Rule) (σ : GS) :=
  Execution.Fired s.theory ex i r σ
abbrev Valid (s : Reading) (ex : Ex) :=
  ex.Valid s.theory.sig s.theory.protocolAndDeductionRules

abbrev observed (ex : Ex) (x : Q) :=
  (Bluetooth.DH.model (Bluetooth.DH.selected ex)).onClass (Bluetooth.DH.Bredr.sound _) x

def SafeInputs (s : Reading) (ex : Ex) :=
  ∀ {i r σ}, Fire s ex i r σ → ∀ x, ⟨"K",true,[x]⟩ ∈ (r.inst E σ).premises →
    Bluetooth.DH.Public (observed ex x)

def Protected (ex : Ex) : Tag → Prop
  | .mac k _ | .cipher _ k => ¬ Bluetooth.DH.Public (observed ex k)
  | _ => False

theorem clearFlag {ex : Ex} {target : Tag} (hidden : Protected ex target)
    (a : Tag) (h : ¬Protected ex a) : flag (target = a) = clear :=
  flag_clear.mpr (fun eq => h (eq ▸ hidden))

theorem publicTagged {ex : Ex} {target : Tag} (hidden : Protected ex target)
    (f : FunctionSymbolName) (xs : List V)
    (ok : ∀ x ∈ xs, Bluetooth.DH.Public (observed ex x.1) ∧ x.2 = clear) :
    tagged target f xs = clear := by
  unfold tagged
  split
  · rename_i a b _
    rw [(ok a (by simp)).2,(ok b (by simp)).2]; exact branch_clear
  · rename_i a _
    exact funext fun p => congrFun (ok a (by simp)).2 (false::p)
  · rename_i a _
    exact funext fun p => congrFun (ok a (by simp)).2 (true::p)
  · rename_i a b _
    rw [(ok a (by simp)).2,clearFlag hidden (.cipher a.1 b.1) (fun h => h (ok b (by simp)).1)]
    exact branch_clear
  · rename_i a b _
    exact funext fun p => congrFun (ok a (by simp)).2 (false::p)
  all_goals first
    | exact rfl
    | exact clearFlag hidden _ (fun h => h.elim)
    | exact clearFlag hidden _ (fun h => h (ok _ (by simp)).1)
    | exact (ok _ (by simp)).2
    | (rename_i a b _; rw [(ok a (by simp)).2,(ok b (by simp)).2]; rfl)

def Clear (t : Tag) (f : Row) : Prop :=
  f.name = "K" ∨ f.name = "In" ∨ f.name = "Out" → ∀ x ∈ f.args, bits t x = clear

def Emitted (s : Reading) (ex : Ex) (t : Tag) :=
  ∃ i r σ, Fire s ex i r σ ∧ r ∈ s.theory.rules ∧
    ∃ p ∈ r.conclusions, p.name = "Out" ∧ ¬ Clear t (p.inst E σ)

variable {s : Reading} {ex : Ex} {t : Tag}

theorem appClear (safe : SafeInputs s ex) (hidden : Protected ex t)
    {i σ} (f : FunSym) (fire : Fire s ex i (appKRule f) σ)
    (pre : ∀ p ∈ (appKRule f).premises, Clear t (p.inst E σ)) :
    ∀ p ∈ (appKRule f).conclusions ++ (appKRule f).actions, Clear t (p.inst E σ) := by
  intro p hp _ x hx
  let xs : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  obtain rfl := List.mem_singleton.mp hp
  obtain rfl := List.mem_singleton.mp hx
  change bits t (cls ((Term.app f.name xs).inst σ)) = clear
  rw [Term.inst_app,app]
  apply publicTagged hidden
  rintro _ mem
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  let fact : Fact TheoryTerm := ⟨"K",true,[q]⟩
  have pq : fact ∈ (appKRule f).premises :=
    List.mem_map_of_mem (f := fun z => (⟨"K",true,[z]⟩ : Fact TheoryTerm)) hq
  exact ⟨safe fire _ (List.mem_map_of_mem (f := Fact.inst E σ) pq),
    pre fact pq (.inl rfl) _ (.head _)⟩

theorem deductionClear (safe : SafeInputs s ex) (hidden : Protected ex t)
    {i r σ} (fire : Fire s ex i r σ) (member : r ∈ messageDeductionRules reference.sig)
    (pre : ∀ p ∈ r.premises, Clear t (p.inst E σ)) :
    ∀ p ∈ r.conclusions ++ r.actions, Clear t (p.inst E σ) := by
  change r ∈ [outRule,inRule,freshKRule,pubKRule] ++ reference.sig.funs.map appKRule at member
  rcases List.mem_append.mp member with basic | app
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at basic
    rcases basic with rfl | rfl | rfl | rfl
    · intro p hp _ x hx
      obtain rfl := List.mem_singleton.mp hp
      exact pre _ (.head _) (.inr (.inr rfl)) x hx
    · intro p hp _ x hx
      simp only [inRule,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> exact pre _ (.head _) (.inl rfl) x hx
    · intro p hp _ x hx
      obtain rfl := List.mem_singleton.mp hp
      obtain rfl := List.mem_singleton.mp hx
      obtain ⟨n,value⟩ := fire.sorted ⟨"x",.fresh⟩
      change bits t (cls (σ ⟨"x",.fresh⟩)) = clear
      rw [value]
      exact clearFlag hidden (.fresh n) (fun h => h)
    · intro p hp _ x hx
      obtain rfl := List.mem_singleton.mp hp
      obtain rfl := List.mem_singleton.mp hx
      obtain ⟨n,value⟩ := fire.sorted ⟨"x",.pub⟩
      change bits t (cls (σ ⟨"x",.pub⟩)) = clear
      rw [value]
      exact clearFlag hidden (.pub n) (fun h => h)
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
    exact appClear safe hidden f fire pre

theorem emitted (valid : Valid s ex) (safe : SafeInputs s ex) (hidden : Protected ex t)
    {i r σ} (fire : Fire s ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (bad : ¬Clear t (p.inst E σ)) : Emitted s ex t := by
  apply Classical.byContradiction
  intro h
  apply bad
  refine fire.premise_invariant valid (Clear t) ?_ p mem
  intro j u τ step hu pre f hf
  rcases List.mem_append.mp hu with normal | fresh
  · rcases List.mem_append.mp normal with protocol | ded
    · have check : s.theory.rules.all (fun r =>
          r.conclusions.all (fun p => p.name != "K" && p.name != "In") &&
          r.actions.all (fun p => p.name != "K" && p.name != "In" && p.name != "Out")) = true := by
        cases s <;> decide +kernel
      obtain ⟨concs,acts⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check u protocol)
      rcases List.mem_append.mp hf with conc | action
      · have clean := List.all_eq_true.mp concs f conc
        simp only [Bool.and_eq_true,bne_iff_ne] at clean
        by_cases out : f.name = "Out"
        · exact Classical.byContradiction (fun bad => h ⟨j,u,τ,step,protocol,f,conc,out,bad⟩)
        · intro names
          rcases names with n|n|n
          · exact (clean.1 n).elim
          · exact (clean.2 n).elim
          · exact (out n).elim
      · have clean := List.all_eq_true.mp acts f action
        simp only [Bool.and_eq_true,bne_iff_ne] at clean
        intro names
        rcases names with n|n|n
        · exact (clean.1.1 n).elim
        · exact (clean.1.2 n).elim
        · exact (clean.2 n).elim
    · exact deductionClear safe hidden step ded pre f hf
  · obtain rfl := List.mem_singleton.mp fresh
    obtain rfl := List.mem_singleton.mp hf
    simp [Clear,Fact.inst]

end
end Bluetooth.Contents

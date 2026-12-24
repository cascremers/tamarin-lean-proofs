import External.looping_signal.Signal.SecrecyAlgebra
import TamarinDyLean.ProtocolProofs.ExecutionInvariant

namespace SignalSecrecy
open Tamarin.Semantics DHObservation SealedExposure
set_option maxHeartbeats 3000000

variable {eqs : List Equation}
abbrev ClassOf (eqs : List Equation) := MsgE FV PV eqs
abbrev FactOf (eqs : List Equation) := GFact FV PV eqs
abbrev row {eqs} (s : String) (xs : List (ClassOf eqs)) : FactOf eqs := ⟨s,false,xs⟩

/-- Classify a fresh value by the unique firing that consumes its linear Fr fact. -/
private def allocated (ex : Execution FV PV eqs) (x : ClassOf eqs)
    (test : GroundRuleInstance FV PV eqs → Prop) : Prop :=
  ∃ (i : Nat) (hi : i < ex.seq.length), row "Fr" [x] ∈ ex.seq[i].1.premises ∧ test ex.seq[i].1

def Own {α : Type} (a b owner : α) : Prop := owner = a ∨ owner = b

def owners (g : GroundRuleInstance FV PV eqs) : List (ClassOf eqs) :=
  (g.conclusions.filter (·.name == "SecretKeys")).filterMap (·.args[0]?)

def sends (g : GroundRuleInstance FV PV eqs) : List (List (ClassOf eqs)) :=
  (g.actions.filter (·.name == "Send")).map (·.args)

noncomputable def tagsFor (ex : Execution FV PV eqs) (a b : ClassOf eqs) : Tags := by
  classical
  exact ⟨fun n => decide (allocated ex (Msg.cls eqs (.fresh n)) (fun g => ∃ k ∈ owners g, Own a b k)),
    fun n => decide (allocated ex (Msg.cls eqs (.fresh n)) (fun g => [Msg.cls eqs (.fresh n),a,b] ∈ sends g))⟩

variable {T : Theory} {ex : Execution FV PV T.sig.equations} {i : Nat} {r : Rule} {σ : GSubst FV PV}
private theorem allocates (fire : Execution.Fired T ex i r σ) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (x : ClassOf T.sig.equations) (fr : row "Fr" [x] ∈ (r.inst _ σ).premises) (test) :
    allocated ex x test ↔ test (r.inst _ σ) := by
  constructor
  · rintro ⟨j,hj,hfr,ok⟩
    obtain rfl := ex.fresh_consumers_unique valid (fun rr hr p hp =>
      bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x
      fire.within hj (fire.same ▸ fr) hfr
    exact fire.same ▸ ok
  · intro ok
    exact ⟨i,fire.within,fire.same ▸ fr,fire.same ▸ ok⟩

abbrev GS := GSubst FV PV
abbrev F (σ : GS) (s : String) := σ ⟨s,.fresh⟩
abbrev V (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev P (σ : GS) (s : String) := σ ⟨s,.pub⟩

def Stamped (tags : Tags) (x : Ground) (key message : Prop) : Prop :=
  ∃ n, x = .fresh n ∧ (tags.key n = true ↔ key) ∧ (tags.message n = true ↔ message)

theorem allocationTags (fire : Execution.Fired T ex i r σ) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (a b : ClassOf T.sig.equations) (name : String)
    (fr : row "Fr" [Msg.cls T.sig.equations (F σ name)] ∈ (r.inst T.sig.equations σ).premises) :
    Stamped (tagsFor ex a b) (F σ name)
      (∃ k ∈ owners (r.inst T.sig.equations σ), Own a b k)
      ([Msg.cls T.sig.equations (F σ name),a,b] ∈ sends (r.inst T.sig.equations σ)) := by
  classical
  obtain ⟨n,value⟩ := fire.sorted ⟨name,.fresh⟩
  change F σ name = .fresh n at value
  rw [value] at fr
  refine ⟨n,value,?_,?_⟩
  · simp only [tagsFor,decide_eq_true_eq]; exact allocates fire valid clean _ fr _
  · rw [value]; simp only [tagsFor,decide_eq_true_eq]; exact allocates fire valid clean _ fr _

theorem Stamped.scalar {tags x k m} (h : Stamped tags x k m) (hk : k) : Scalar (view tags (cls x)) := by
  obtain ⟨n,rfl,key,_⟩ := h
  change (if tags.key n then 1 else 0) = (1 : Fin 3)
  rw [key.mpr hk]; rfl

theorem Stamped.public {tags x k m} (h : Stamped tags x k m) (hk : ¬ k) : Public (view tags (cls x)).1 := by
  obtain ⟨n,rfl,key,_⟩ := h
  change Public (atom (tags.key n))
  rw [Bool.eq_false_iff.mpr (fun z => hk (key.mp z))]
  exact atomPublic

theorem Stamped.clear {tags x k m} (h : Stamped tags x k m) (hm : ¬ m) :
    visible (view tags (cls x)).2 = Exposure.clear := by
  obtain ⟨n,rfl,_,msg⟩ := h
  exact funext fun _ => Bool.eq_false_iff.mpr (fun z => hm (msg.mp z))

theorem Stamped.visible {tags x k m} (h : Stamped tags x k m) (hm : m) :
    visible (view tags (cls x)).2 [] = true := by
  obtain ⟨n,rfl,_,msg⟩ := h
  exact msg.mpr hm

theorem Stamped.share {tags x k m} (h : Stamped tags x k m) : Safe (view tags (cls (share x))) := by
  obtain ⟨n,rfl,_⟩ := h
  exact shareSafe tags n

/-- Secret-key facts retain the ownership of both exponents. Each protected
public share gives a marked DH result with a protected exponent. -/
def invariant (tags : Tags) (a b : C) (f : FactOf E) : Prop :=
  let q (j : Nat) := f.args[j]?.getD (cls (literal ""))
  let v (j : Nat) := view tags (q j)
  match f.name with
  | "In" | "Out" | "K" => Safe (v 0)
  | "SecretKeys" => (Own a b (q 0) → Scalar (v 1) ∧ Scalar (v 2)) ∧
      (¬ Own a b (q 0) → Safe (v 1) ∧ Safe (v 2))
  | "PublicKeys" => Own a b (q 0) → PublicShare (v 1) ∧ PublicShare (v 2)
  | "Session" => q 1 = a → q 4 = b → Secret (v 6) ∧ Secret (v 7)
  | "EphemeralDH" => (q 0 ≠ a ∨ q 1 ≠ b) → Safe (v 2)
  | "Send" => q 1 = a → q 2 = b → visible (v 0).2 [] = true
  | _ => True

end SignalSecrecy

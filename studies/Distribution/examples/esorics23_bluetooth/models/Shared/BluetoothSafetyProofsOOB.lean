import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsDH

/-! A trace invariant for secure out-of-band pairing.
The flags I and R select which participants receive a public share
through an out-of-band channel. The offset n accounts for the two
additional key size fields in BLE. -/

namespace Bluetooth.DH
open Tamarin.Semantics
open Classical
noncomputable section

def selected {E} (ex : Execution FV PV E) (x : FV) : Bool :=
  decide (ex.AllocatedAt "InitBeginECDH" (Msg.cls E (.fresh x)) ∨
    ex.AllocatedAt "RespComputeECDH" (Msg.cls E (.fresh x)))

structure Setup (T : Theory) where
  sound : ∀ sel, (model sel).Respects T.sig.equations
  clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true
  deduction : messageDeductionRules T.sig =
    [outRule,inRule,freshKRule,pubKRule] ++ T.sig.funs.map appKRule

variable {T : Theory} (C : Setup T) {ex : Execution FV PV T.sig.equations}

abbrev value (ex : Execution FV PV T.sig.equations) (x : MsgE FV PV T.sig.equations) :=
  (model (selected ex)).onClass (C.sound _) x

def good {E : List Equation} (n : Nat) (I R : Bool) (v : MsgE FV PV E → View)
    (f : GFact FV PV E) : Prop :=
  let field := fun i : Nat => (f.args[i]?.map v).getD zero
  match f.name with
  | "In" | "Out" | "K" => Public (field 0)
  | "LowEntropy" | "LowEntropyf1" | "LowEntropyf4" => False
  | "InitBeginECDH" => (field n []).1 = 1 ∧ Share (left (field (n+1)))
  | "InitComputeECDH" | "RespComputeECDH" =>
    (field (n+2) []).1 = 1 ∧ Share (left (field n))
  | "InitEndECDH" | "RespEndECDH" | "InitReadySecOOB" | "RespReadySecOOB"
  | "InitDoneSecOOBinout_out" | "RespDoneSecOOBinout_out" =>
    Share (field n) ∧ (Share (field (n+1)) → Secret (field (n+2)))
  | "InitOOBchannel" | "RespOOBchannel" => Share (right (right (right (field 0))))
  | "InitWaitOOBOutput" => I = false
  | "RespWaitOOBOutput" => R = false
  | "InitSecOOBSendRandom" => (I = true → Secret (field (n+2))) ∧ Public (field (n+5))
  | "InitEndedStep2" => (I = true → Secret (field (n+2))) ∧ Public (field (n+3))
  | "RespEndedStep2" => (R = true → Secret (field (n+2))) ∧ Public (field (n+3))
  | "InitDoneSecOOBexchange" | "InitSendDHKeyCheck" | "InitEndedDHKeyCheck" | "InitSecExpectKeysize" =>
    I = true → Secret (field (n+2))
  | "RespDoneSecOOBexchange" | "RespEndedDHKeyCheck" | "RespSecExpectKeysize" =>
    R = true → Secret (field (n+2))
  | "InitiatorFinishedSecPairing" => I = true → Secret (left (field (n+3)))
  | "ResponderFinishedSecPairing" => R = true → Secret (left (field (n+3)))
  | _ => True

def every {α : Type} (P : α → Prop) (xs : List α) := xs.foldr (fun x z => P x ∧ z) True

theorem every_iff {α : Type} (P : α → Prop) (xs : List α) : every P xs ↔ ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih =>
    change P x ∧ every P xs ↔ _
    simp [ih]

def preserves (ex : Execution FV PV T.sig.equations) (n : Nat) (I R : Bool) (r : Rule) :=
  ∀ i σ, Execution.Fired T ex i r σ →
    every (good n I R (value C ex)) (r.inst _ σ).premises →
    every (good n I R (value C ex)) ((r.inst _ σ).conclusions ++ (r.inst _ σ).actions)

abbrev observation (ex : Execution FV PV T.sig.equations) (σ : GSubst FV PV) (x : Var) :=
  (model (selected ex)).eval (σ x)

include C in
theorem allocated (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (s : String)
    (fr : ⟨"Fr",false,[.var ⟨s,.fresh⟩]⟩ ∈ r.premises) :
    observation (T := T) ex σ ⟨s,.fresh⟩ = scalar
      (r.actions.any (fun f => f.name == "InitBeginECDH" || f.name == "RespComputeECDH")) := by
  obtain ⟨x,hx⟩ := fire.sorted ⟨s,.fresh⟩
  have frm := List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) fr
  change ⟨"Fr",false,[Msg.cls _ (σ ⟨s,.fresh⟩)]⟩ ∈ (r.inst T.sig.equations σ).premises at frm
  unfold observation
  rw [hx] at frm ⊢
  change scalar (selected ex x) = _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [selected,decide_eq_true_eq,fire.allocated_iff valid C.clean frm,
    List.any_eq_true,Bool.or_eq_true,beq_iff_eq]
  grind

theorem publicVar {i r σ} (fire : Execution.Fired T ex i r σ) (s : String) :
    observation (T := T) ex σ ⟨s,.pub⟩ = literal := by
  obtain ⟨p,hp⟩ := fire.sorted ⟨s,.pub⟩
  unfold observation
  rw [hp]
  rfl

theorem shift {x y : View} (h : (y []).1 = 1) (s : Share x) : Secret (power x y) := by
  change (x []).2 (0 + (y []).1) = true
  rw [h]
  exact s

theorem preservesApp (n : Nat) (I R : Bool) (f : FunSym) :
    preserves C ex n I R (appKRule f) := by
  intro i σ fire pre
  let xs : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  change (Public ((model (selected ex)).eval ((Term.app f.name xs).inst σ)) ∧ True)
  refine ⟨?_,trivial⟩
  rw [Term.inst_app,EquationModel.eval,EquationModel.evalList_eq_map]
  apply publicOp
  rintro _ mem
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  exact (every_iff _ _).mp pre ((⟨"K",true,[x]⟩ : Fact TheoryTerm).inst _ σ)
    (List.mem_map_of_mem (List.mem_map_of_mem (f := fun t => (⟨"K",true,[t]⟩ : Fact TheoryTerm)) hx))

theorem preservesDeduction (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (n : Nat) (I R : Bool) (r : Rule) (hr : r ∈ messageDeductionRules T.sig) :
    preserves C ex n I R r := by
  rw [C.deduction] at hr
  rcases List.mem_append.mp hr with basic | app
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at basic
    rcases basic with rfl | rfl | rfl | rfl
    · exact fun _ _ _ pre => ⟨pre.1,trivial⟩
    · exact fun _ _ _ pre => ⟨pre.1,pre.1,trivial⟩
    · intro i σ fire _
      have h := allocated C valid fire "x" (.head _)
      change Public (observation (T := T) ex σ ⟨"x",.fresh⟩) ∧ True
      rw [h]
      exact ⟨publicScalar,trivial⟩
    · intro i σ fire _
      change Public (observation (T := T) ex σ ⟨"x",.pub⟩) ∧ True
      rw [publicVar fire "x"]
      exact ⟨publicLiteral,trivial⟩
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
    exact preservesApp C n I R f

theorem invariant (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (n : Nat) (I R : Bool) (protocol : ∀ r ∈ T.rules, preserves C ex n I R r)
    {f t} (seen : ex.trace.actionOccursAt f t) : good n I R (value C ex) f := by
  refine Execution.valid_action_invariant valid _ ?_ seen
  intro i r σ fire hr pre p hp
  have step : preserves C ex n I R r := by
    rcases List.mem_append.mp hr with normal | fresh
    · rcases List.mem_append.mp normal with prot | ded
      · exact protocol r prot
      · exact preservesDeduction C valid n I R r ded
    · obtain rfl := List.mem_singleton.mp fresh
      exact fun _ _ _ _ => ⟨trivial,trivial⟩
  apply (every_iff _ _).mp (step i σ fire _) (p.inst _ σ)
  · simpa only [Rule.inst,List.map_append] using List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) hp
  · apply (every_iff _ _).mpr
    rintro _ hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact pre q hq

/-- A key marked after a second exponentiation cannot be supplied by a
knowledge action in the same execution. -/
theorem hidden (n : Nat) (I R : Bool)
    (protocol : ∀ {ex : Execution FV PV T.sig.equations},
      ex.Valid T.sig T.protocolAndDeductionRules → ∀ r ∈ T.rules, preserves C ex n I R r)
    {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f g t u} (finish : tr.actionOccursAt f t) (known : tr.actionOccursAt g u)
    (x : MsgE FV PV T.sig.equations)
    (marked : ∀ v, good n I R v f → Secret (left (v x)))
    (publicKey : ∀ v, good n I R v g → Public (v x)) : False := by
  obtain ⟨ex,valid,rfl⟩ := valid
  have yes := marked _ (invariant C valid n I R (protocol valid) finish)
  have no := (publicKey _ (invariant C valid n I R (protocol valid) known) [false]).2
  exact Bool.noConfusion (yes.symm.trans no)

end
end Bluetooth.DH

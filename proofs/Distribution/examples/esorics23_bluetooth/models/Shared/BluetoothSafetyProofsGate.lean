import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsOOB

/-! When a participant only receives out-of-band data, confirmation
requires the literal zero in its own nonce position. Its peer, configured
for both directions, has no corresponding input. Track this mismatch
using the DH key observation and a second observation of confirmations.

The second observation retains the key only if the third payload field
has the literal marker. In particular a fresh nonce in this position
hides the key. It is still public on every message derivable from public
inputs. -/

namespace Bluetooth.DH.Gate
open Tamarin.Semantics

def gate (k m : View) := if (m [true,true,false]).2 2 then k else zero

def second (f : FunctionSymbolName) (xs : List (View × View)) : View :=
  match f.text,xs with
  | "hmac_sha256",[k,m] | "aes_cmac",[k,m] => gate k.1 m.1
  | "f1",[a,b,k,d] | "f4",[a,b,k,d] | "g2",[a,b,k,d] => gate k.1 (branch a.1 (branch b.1 d.1))
  | "f2",[k,a,b,c,d,e] => gate k.1 (branch a.1 (branch b.1 (branch c.1 (branch d.1 e.1))))
  | "f3",[k,a,b,c,d,e,g] | "f6",[k,a,b,c,d,e,g] =>
    gate k.1 (branch a.1 (branch b.1 (branch c.1 (branch d.1 (branch e.1 g.1)))))
  | _,_ => op f (xs.map Prod.snd)

def observer (sel : FV → Bool) : EquationModel FV PV (View × View) :=
  ⟨fun n => (scalar (sel n),zero),fun _ => (literal,zero),
    fun f xs => (op f (xs.map Prod.fst),second f xs)⟩

mutual
theorem first (sel : FV → Bool) (x : Msg FV PV) :
    ((observer sel).eval x).1 = (model sel).eval x := by
  cases x with
  | fresh | pub => rfl
  | var v => cases v
  | app f xs =>
    rw [EquationModel.eval,EquationModel.eval]
    exact congrArg (op f) (firstList sel xs)
theorem firstList (sel : FV → Bool) (xs : List (Msg FV PV)) :
    ((observer sel).evalList xs).map Prod.fst = (model sel).evalList xs := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [EquationModel.evalList,List.map_cons,first sel a,firstList sel xs]
end

theorem publicGate {k : View} (m : View) (hk : Public k) : Public (gate k m) := by
  unfold gate
  split <;> first | exact hk | exact publicZero

theorem publicSecond (f : FunctionSymbolName) (xs : List (View × View))
    (ok : ∀ x ∈ xs, Public x.1 ∧ Public x.2) : Public (second f xs) := by
  unfold second
  split
  all_goals first
    | exact publicGate _ (ok _ (by simp)).1
    | apply publicOp
      rintro _ h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact (ok x hx).2

structure System (T : Theory) where
  setup : Setup T
  sound : ∀ sel, (observer sel).Respects T.sig.equations
  n : Nat
  init : Bool

variable {T : Theory} (B : System T) {ex : Execution FV PV T.sig.equations}

noncomputable def extra (ex : Execution FV PV T.sig.equations) (f : GFact FV PV T.sig.equations) : Prop :=
  let v := (observer (selected ex)).onClass (B.sound _)
  let field := fun i : Nat => (f.args[i]?.map v).getD (zero,zero)
  let flag := fun i : Nat => ((field i).1 []).2 2
  let n := B.n
  match f.name with
  | "Out" | "In" | "K" => Public (field 0).2
  | "InitWaitOOBInout" | "InitDoneSecOOBinout_out" => B.init = false
  | "RespWaitOOBInout" | "RespDoneSecOOBinout_out" => B.init = true
  | "InitDoneSecOOBexchange" | "InitSecOOBSendRandom" =>
    (B.init = true → flag (n+3) = true) ∧ flag (n+4) = false
  | "RespDoneSecOOBexchange" =>
    (B.init = false → flag (n+3) = true) ∧ flag (n+4) = false
  | "InitEndedStep2" | "InitSendDHKeyCheck" =>
    (B.init = true → flag (n+5) = true) ∧ flag (n+6) = false
  | "RespEndedStep2" =>
    (B.init = false → flag (n+5) = true) ∧ flag (n+6) = false
  | "InitEndedDHKeyCheck" | "InitSecExpectKeysize" | "InitiatorFinishedSecPairing" => B.init = false
  | "RespEndedDHKeyCheck" | "RespSecExpectKeysize" | "ResponderFinishedSecPairing" => B.init = true
  | _ => True

abbrev base (ex : Execution FV PV T.sig.equations) := good B.n true true (value B.setup ex)
def keeps (ex : Execution FV PV T.sig.equations) (r : Rule) :=
  ∀ i σ, Execution.Fired T ex i r σ →
    every (base B ex) (r.inst _ σ).premises → every (extra B ex) (r.inst _ σ).premises →
    every (extra B ex) ((r.inst _ σ).conclusions ++ (r.inst _ σ).actions)

theorem freshFlag {i r σ} (fire : Execution.Fired T ex i r σ) (s : String) :
    (((observer (selected ex)).eval (σ ⟨s,.fresh⟩)).1 []).2 2 = false := by
  obtain ⟨x,hx⟩ := fire.sorted ⟨s,.fresh⟩
  rw [hx]
  rfl

theorem publicVariable {i r σ} (fire : Execution.Fired T ex i r σ) (s : String) :
    ((observer (selected ex)).eval (σ ⟨s,.pub⟩)).2 = zero := by
  obtain ⟨x,hx⟩ := fire.sorted ⟨s,.pub⟩
  rw [hx]
  rfl

theorem freshVariable {i r σ} (fire : Execution.Fired T ex i r σ) (s : String) :
    ((observer (selected ex)).eval (σ ⟨s,.fresh⟩)).2 = zero := by
  obtain ⟨x,hx⟩ := fire.sorted ⟨s,.fresh⟩
  rw [hx]
  rfl

theorem impossible {sel : FV → Bool} {key : Msg FV PV} {b : Bool}
    (hidden : Secret ((model sel).eval key)) (flag : b = true)
    (visible : Public (if b then ((observer sel).eval key).1 else zero)) : False := by
  rw [ite_eq_left flag,first] at visible
  exact Bool.noConfusion (hidden.symm.trans (visible []).2)

theorem clearGate {b : Bool} (key : View) (h : b = false) :
    Public (if b then key else zero) := by
  simp [h,publicZero]

theorem publicApp (f : FunSym) : keeps B ex (appKRule f) := by
  intro i σ fire prior pre
  let xs : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  change Public ((observer (selected ex)).eval ((Term.app f.name xs).inst σ)).2 ∧ True
  refine ⟨?_,trivial⟩
  rw [Term.inst_app,EquationModel.eval,EquationModel.evalList_eq_map]
  apply publicSecond
  rintro _ mem
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  rw [first]
  constructor
  · exact (every_iff _ _).mp prior ((⟨"K",true,[x]⟩ : Fact TheoryTerm).inst _ σ)
      (List.mem_map_of_mem (List.mem_map_of_mem (f := fun t => (⟨"K",true,[t]⟩ : Fact TheoryTerm)) hx))
  · exact (every_iff _ _).mp pre ((⟨"K",true,[x]⟩ : Fact TheoryTerm).inst _ σ)
      (List.mem_map_of_mem (List.mem_map_of_mem (f := fun t => (⟨"K",true,[t]⟩ : Fact TheoryTerm)) hx))

theorem deduction (r : Rule) (hr : r ∈ messageDeductionRules T.sig) : keeps B ex r := by
  rw [B.setup.deduction] at hr
  rcases List.mem_append.mp hr with basic | app
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at basic
    rcases basic with rfl | rfl | rfl | rfl
    · exact fun _ _ _ _ pre => ⟨pre.1,trivial⟩
    · exact fun _ _ _ _ pre => ⟨pre.1,pre.1,trivial⟩
    · intro _ σ fire _ _
      change Public ((observer (selected ex)).eval (σ ⟨"x",.fresh⟩)).2 ∧ True
      rw [freshVariable fire "x"]
      exact ⟨publicZero,trivial⟩
    · intro _ σ fire _ _
      change Public ((observer (selected ex)).eval (σ ⟨"x",.pub⟩)).2 ∧ True
      rw [publicVariable fire "x"]
      exact ⟨publicZero,trivial⟩
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
    exact publicApp B f

theorem invariant (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (prior : ∀ r ∈ T.rules, preserves B.setup ex B.n true true r)
    (protocol : ∀ r ∈ T.rules, keeps B ex r)
    {f t} (seen : ex.trace.actionOccursAt f t) : extra B ex f := by
  suffices base B ex f ∧ extra B ex f from this.2
  refine Execution.valid_action_invariant valid (fun a => base B ex a ∧ extra B ex a) ?_ seen
  intro i r σ fire hr pre p hp
  have step : preserves B.setup ex B.n true true r ∧ keeps B ex r := by
    rcases List.mem_append.mp hr with normal | fresh
    · rcases List.mem_append.mp normal with prot | ded
      · exact ⟨prior r prot,protocol r prot⟩
      · exact ⟨preservesDeduction B.setup valid _ _ _ r ded,deduction B r ded⟩
    · obtain rfl := List.mem_singleton.mp fresh
      exact ⟨fun _ _ _ _ => ⟨trivial,trivial⟩,fun _ _ _ _ _ => ⟨trivial,trivial⟩⟩
  have premises : every (base B ex) (r.inst _ σ).premises ∧ every (extra B ex) (r.inst _ σ).premises := by
    constructor <;> apply (every_iff _ _).mpr <;> rintro _ hm <;> obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    · exact (pre q hq).1
    · exact (pre q hq).2
  have member : p.inst _ σ ∈ (r.inst T.sig.equations σ).conclusions ++ (r.inst T.sig.equations σ).actions := by
    simpa only [Rule.inst,List.map_append] using List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) hp
  exact ⟨(every_iff _ _).mp (step.1 i σ fire premises.1) _ member,
    (every_iff _ _).mp (step.2 i σ fire premises.1 premises.2) _ member⟩

end Bluetooth.DH.Gate

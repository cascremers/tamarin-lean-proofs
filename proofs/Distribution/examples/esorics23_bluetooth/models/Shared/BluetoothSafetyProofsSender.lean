import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsOOB

/-! Privacy for the sender of out-of-band data. Mark the fresh value
sent over that channel. If a confirmation is public, it can contain a
marked value in the third field only when its DH key is protected.

For an incompatible bidirectional peer, one key check cannot fire. If
that was the responder check, no public confirmation can contain the
marked value. If it was the initiator check, no public ciphertext can
carry a protected encryption key. -/

namespace Bluetooth.DH.Sender
open Tamarin.Semantics

structure Mode where
  init : Bool
  both : Bool

def gate (mode : Mode) (k m : View) : View :=
  if mode.init && mode.both || !(k []).2 0 then left (right (right m)) else zero

def cipher (mode : Mode) (text k : View) : View :=
  branch text (if !mode.init && mode.both then left k else zero)

def second (mode : Mode) (f : FunctionSymbolName) (xs : List (View × View)) : View :=
  match f.text,xs with
  | "hmac_sha256",[k,m] | "aes_cmac",[k,m] => gate mode k.1 m.2
  | "f1",[a,b,k,d] | "f4",[a,b,k,d] | "g2",[a,b,k,d] => gate mode k.1 (branch a.2 (branch b.2 d.2))
  | "f2",[k,a,b,c,d,e] => gate mode k.1 (branch a.2 (branch b.2 (branch c.2 (branch d.2 e.2))))
  | "f3",[k,a,b,c,d,e,g] | "f6",[k,a,b,c,d,e,g] =>
    gate mode k.1 (branch a.2 (branch b.2 (branch c.2 (branch d.2 (branch e.2 g.2)))))
  | "senc",[a,b] => cipher mode a.2 b.1
  | "sdec",[c,_] => left c.2
  | _,_ => op f (xs.map Prod.snd)

def observer (mode : Mode) (mark : FV → Bool) (sel : FV → Bool) : EquationModel FV PV (View × View) :=
  ⟨fun n => (scalar (sel n),fun _ => (0,fun _ => mark n)),fun _ => (literal,zero),
    fun f xs => (op f (xs.map Prod.fst),second mode f xs)⟩

variable (mode : Mode) (mark : FV → Bool)

mutual
theorem first (sel : FV → Bool) (x : Msg FV PV) :
    ((observer mode mark sel).eval x).1 = (model sel).eval x := by
  cases x with
  | fresh | pub => rfl
  | var v => cases v
  | app f xs =>
    rw [EquationModel.eval,EquationModel.eval]
    exact congrArg (op f) (firstList sel xs)
theorem firstList (sel : FV → Bool) (xs : List (Msg FV PV)) :
    ((observer mode mark sel).evalList xs).map Prod.fst = (model sel).evalList xs := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [EquationModel.evalList,List.map_cons,first sel a,firstList sel xs]
end

theorem publicGate (k : View) {m : View} (hm : Public m) : Public (gate mode k m) := by
  unfold gate
  split
  · exact fun p => hm (true :: true :: false :: p)
  · exact publicZero

theorem publicCipher {text k : View} (h : Public text) (hk : Public k) :
    Public (cipher mode text k) := by
  refine publicPair h ?_
  split
  · exact fun p => hk (false :: p)
  · exact publicZero

theorem publicSecond (f : FunctionSymbolName) (xs : List (View × View))
    (ok : ∀ x ∈ xs, Public x.1 ∧ Public x.2) : Public (second mode f xs) := by
  unfold second
  split
  all_goals first
    | apply publicGate
      repeat' first | apply publicPair | exact (ok _ (by simp)).2
    | exact publicCipher mode (ok _ (by simp)).2 (ok _ (by simp)).1
    | exact fun p => (ok _ (by simp)).2 (false :: p)
    | apply publicOp
      rintro _ h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact (ok x hx).2

structure System (T : Theory) where
  setup : Setup T
  mode : Mode
  sound : ∀ mark sel, (observer mode mark sel).Respects T.sig.equations
  n : Nat

variable {T : Theory} (B : System T) {ex : Execution FV PV T.sig.equations}

noncomputable def tagged {E} (ex : Execution FV PV E) (x : FV) : Bool := by
  classical
  exact decide (ex.AllocatedAt "InitSentOOB" (Msg.cls E (.fresh x)) ∨
    ex.AllocatedAt "RespSentSecOOB" (Msg.cls E (.fresh x)))

noncomputable abbrev inspect (ex : Execution FV PV T.sig.equations) :=
  observer B.mode (tagged ex) (selected ex)

noncomputable def extra (ex : Execution FV PV T.sig.equations) (f : GFact FV PV T.sig.equations) : Prop :=
  let v := (inspect B ex).onClass (B.sound _ _)
  let field := fun i : Nat => (f.args[i]?.map v).getD (zero,zero)
  let n := B.n
  let I := B.mode.init
  let D := B.mode.both
  match f.name with
  | "Out" | "In" | "K" => Public (field 0).2
  | "InitWaitOOBInput" | "InitWaitOOBInout" | "InitDoneSecOOBinout_out" => I = false
  | "RespWaitOOBInput" | "RespWaitOOBInout" | "RespDoneSecOOBinout_out" => I = true
  | "InitDoneSecOOBexchange" | "InitSecOOBSendRandom" => I = true →
    Secret (field (n+3)).2 ∧ Public (field (n+4)).2
  | "RespDoneSecOOBexchange" => I = false →
    Secret (field (n+3)).2 ∧ Public (field (n+4)).2
  | "InitEndedStep2" | "InitSendDHKeyCheck" => I = true →
    Secret (field (n+5)).2 ∧ Public (field (n+6)).2
  | "RespEndedStep2" => I = false →
    Secret (field (n+5)).2 ∧ Public (field (n+6)).2
  | "InitEndedDHKeyCheck" | "InitSecExpectKeysize" =>
    D = false ∧ (I = true → Secret (field (n+2)).1)
  | "RespEndedDHKeyCheck" | "RespSecExpectKeysize" =>
    (D = true → I = false) ∧ (I = false → Secret (field (n+2)).1)
  | "InitiatorFinishedSecPairing" =>
    D = false ∧ (I = true → Secret (left (field (n+3)).1))
  | "ResponderFinishedSecPairing" =>
    D = false ∧ (I = false → Secret (left (field (n+3)).1))
  | _ => True

abbrev base (ex : Execution FV PV T.sig.equations) :=
  good B.n (!B.mode.init) B.mode.init (value B.setup ex)
def keeps (ex : Execution FV PV T.sig.equations) (r : Rule) :=
  ∀ i σ, Execution.Fired T ex i r σ →
    every (base B ex) (r.inst _ σ).premises → every (extra B ex) (r.inst _ σ).premises →
    every (extra B ex) ((r.inst _ σ).conclusions ++ (r.inst _ σ).actions)

theorem publicVariable {i r σ} (fire : Execution.Fired T ex i r σ) (s : String) :
    ((inspect B ex).eval (σ ⟨s,.pub⟩)).2 = zero := by
  obtain ⟨x,hx⟩ := fire.sorted ⟨s,.pub⟩
  rw [hx]
  rfl

theorem allocation (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (s : String)
    (fr : ⟨"Fr",false,[.var ⟨s,.fresh⟩]⟩ ∈ r.premises) :
    ((inspect B ex).eval (σ ⟨s,.fresh⟩)).2 = fun _ => (0,fun _ =>
      r.actions.any (fun f => f.name == "InitSentOOB" || f.name == "RespSentSecOOB")) := by
  classical
  obtain ⟨x,hx⟩ := fire.sorted ⟨s,.fresh⟩
  have frm := List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) fr
  change ⟨"Fr",false,[Msg.cls _ (σ ⟨s,.fresh⟩)]⟩ ∈ (r.inst T.sig.equations σ).premises at frm
  rw [hx] at frm ⊢
  funext p
  refine Prod.ext rfl (funext fun d => ?_)
  change tagged ex x = _
  apply Bool.eq_iff_iff.mpr
  simp only [tagged,decide_eq_true_eq,fire.allocated_iff valid B.setup.clean frm,
    List.any_eq_true,Bool.or_eq_true,beq_iff_eq]
  grind

/-- A public confirmation on a marked field requires a protected
DH key. With no responding check, it cannot occur at all. -/
theorem protectedKey {k x : View} (tag : Secret x)
    (visible : Public (if mode.init && mode.both || !(k []).2 0 then x else zero)) :
    Secret k ∧ (mode.init = true → mode.both = false) := by
  split at visible
  · exact Bool.noConfusion (tag.symm.trans (visible []).2)
  · rename_i h
    simp [Secret] at *
    grind

theorem privateGate {k x : View} (h : Secret k) (off : (mode.init && mode.both) = false) :
    Public (if mode.init && mode.both || !(k []).2 0 then x else zero) := by
  simp [Secret] at h
  simp [h,off,publicZero]

theorem publicField (k : View) {x : View} (pub : Public x) :
    Public (if mode.init && mode.both || !(k []).2 0 then x else zero) := by
  split <;> first | exact pub | exact publicZero

theorem ordinaryCipher (k : View) (off : mode.both = false) : Public (cipher mode zero k) := by
  unfold cipher
  simp [off,publicPair publicZero publicZero]

theorem requiresSender {k : View} (side : mode.init = false) (secret : Secret (left k))
    (sent : Public (cipher mode zero k)) : mode.both = false := by
  apply Classical.byContradiction
  intro h
  have reveal := (sent [true]).2
  change ((if !mode.init && mode.both then left k else zero) []).2 0 = false at reveal
  have both : mode.both = true := by cases e : mode.both <;> first | rfl | contradiction
  simp [side,both] at reveal
  exact Bool.noConfusion (secret.symm.trans reveal)

theorem publicApp (f : FunSym) : keeps B ex (appKRule f) := by
  intro i σ fire prior pre
  let xs : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  change Public ((inspect B ex).eval ((Term.app f.name xs).inst σ)).2 ∧ True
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

theorem deduction (valid : ex.Valid T.sig T.protocolAndDeductionRules) (r : Rule) (hr : r ∈ messageDeductionRules T.sig) : keeps B ex r := by
  rw [B.setup.deduction] at hr
  rcases List.mem_append.mp hr with basic | app
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at basic
    rcases basic with rfl | rfl | rfl | rfl
    · exact fun _ _ _ _ pre => ⟨pre.1,trivial⟩
    · exact fun _ _ _ _ pre => ⟨pre.1,pre.1,trivial⟩
    · intro _ σ fire _ _
      change Public ((inspect B ex).eval (σ ⟨"x",.fresh⟩)).2 ∧ True
      rw [allocation B valid fire "x" (.head _)]
      exact ⟨publicZero,trivial⟩
    · intro _ σ fire _ _
      change Public ((inspect B ex).eval (σ ⟨"x",.pub⟩)).2 ∧ True
      rw [publicVariable B fire "x"]
      exact ⟨publicZero,trivial⟩
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
    exact publicApp B f

theorem invariant (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (prior : ∀ r ∈ T.rules, preserves B.setup ex B.n (!B.mode.init) B.mode.init r)
    (protocol : ∀ r ∈ T.rules, keeps B ex r)
    {f t} (seen : ex.trace.actionOccursAt f t) : extra B ex f := by
  suffices base B ex f ∧ extra B ex f from this.2
  refine Execution.valid_action_invariant valid (fun a => base B ex a ∧ extra B ex a) ?_ seen
  intro i r σ fire hr pre p hp
  have step : preserves B.setup ex B.n (!B.mode.init) B.mode.init r ∧ keeps B ex r := by
    rcases List.mem_append.mp hr with normal | fresh
    · rcases List.mem_append.mp normal with prot | ded
      · exact ⟨prior r prot,protocol r prot⟩
      · exact ⟨preservesDeduction B.setup valid _ _ _ r ded,deduction B valid r ded⟩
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

end Bluetooth.DH.Sender

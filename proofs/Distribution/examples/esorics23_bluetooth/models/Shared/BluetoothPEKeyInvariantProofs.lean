import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsNumeric
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothChannelProofs

/-!
For the first round, add a second observation to the DH model. A marked
commitment payload is clear only if its first share has the DH mark and
its nonce is still marked. The marks in this second observation concern
only the prefix before the initiator releases its first nonce.
-/

namespace Bluetooth.DH.PE
open Tamarin.Semantics
open Bluetooth.Channel

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev Bits := List Bool → Bool
abbrev Data := View × Bits
def empty : Bits := fun _ => false
def pair (x y : Bits) : Bits
  | [] => false
  | false::p => x p
  | true::p => y p
def combine (x y : Data) : Data := (branch x.1 y.1, pair x.2 y.2)
def commit (k m : Data) : Bits := fun _ =>
  m.2 [true,true] && !((m.1 [false]).2 1 && k.2 [])

def tag (f : FunctionSymbolName) (xs : List Data) : Bits :=
  match f.text,xs with
  | "pair",[a,b] => pair a.2 b.2
  | "fst",[a] => fun p => a.2 (false::p)
  | "snd",[a] => fun p => a.2 (true::p)
  | "mult",[a,b] | "xor",[a,b] => fun p => xor (a.2 p) (b.2 p)
  | "inv",[a] | "exp",[a,_] | "senc",[a,_] | "sdec",[a,_]
  | "split1",[a] | "recover",[a,_] | "extract_e",[a] | "get_nonce",a::_ => a.2
  | "e",[_,_,a] | "c1",_::a::_ => a.2
  | "hmac_sha256",[k,m] | "aes_cmac",[k,m] => commit k m
  | "f1",[a,b,k,d] | "f4",[a,b,k,d] | "g2",[a,b,k,d] => commit k (combine a (combine b d))
  | "f2",[k,a,b,c,d,e] => commit k (combine a (combine b (combine c (combine d e))))
  | "f3",[k,a,b,c,d,e,g] | "f6",[k,a,b,c,d,e,g] =>
    commit k (combine a (combine b (combine c (combine d (combine e g)))))
  | _,_ => empty

def readout (sel : FV → Bool) (marks : FV → Bits) : EquationModel FV PV Data :=
  ⟨fun n => (scalar (sel n),marks n),fun _ => (literal,empty),
    fun f xs => (op f (xs.map Prod.fst),tag f xs)⟩

mutual
theorem first (sel : FV → Bool) (marks : FV → Bits) (x : Msg FV PV) :
    ((readout sel marks).eval x).1 = (model sel).eval x := by
  cases x with
  | fresh | pub => rfl
  | var v => cases v
  | app f xs =>
    rw [EquationModel.eval,EquationModel.eval]
    exact congrArg (op f) (firstList sel marks xs)
theorem firstList (sel : FV → Bool) (marks : FV → Bits) (xs : List (Msg FV PV)) :
    ((readout sel marks).evalList xs).map Prod.fst = (model sel).evalList xs := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [EquationModel.evalList,List.map_cons,first sel marks a,firstList sel marks xs]
end

def Clear (x : Bits) := ∀ p, x p = false
theorem clearPair {x y : Bits} (a : Clear x) (b : Clear y) : Clear (pair x y) := by
  rintro (_ | ⟨t,p⟩)
  · rfl
  · cases t <;> first | exact a p | exact b p

theorem clearCommit {k m : Data} (h : Clear m.2) : Clear (commit k m) := by
  intro p
  simp [commit,h _]

theorem clearOp (f : FunctionSymbolName) (xs : List Data) (h : ∀ x ∈ xs, Clear x.2) :
    Clear (tag f xs) := by
  unfold tag
  split
  · exact clearPair (h _ (by simp)) (h _ (by simp))
  · exact fun p => h _ (by simp) (false :: p)
  · exact fun p => h _ (by simp) (true :: p)
  all_goals try
    rename_i a b _
    intro p
    simp [(h a (by simp) p),(h b (by simp) p)]
  all_goals repeat' first | exact fun _ => rfl | apply clearCommit | apply clearPair | exact h _ (by simp)

noncomputable section

structure Config (T : Theory) where
  setup : Setup T
  sound : ∀ sel marks, (readout sel marks).Respects T.sig.equations
  n : Nat

variable {T : Theory} (B : Config T) {ex : Execution FV PV T.sig.equations}
def marks (T : Theory) (ex : Execution FV PV T.sig.equations) (x : FV) : Bits :=
  fun _ => !(Flow.marks T ex "K" x [])
abbrev obs (ex : Execution FV PV T.sig.equations) (σ : GSubst FV PV) (x : Var) :=
  (readout (selected ex) (marks T ex)).eval (σ x)
abbrev read (ex : Execution FV PV T.sig.equations) :=
  (readout (selected ex) (marks T ex)).onClass (B.sound _ _)

include B in
theorem fresh (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (s : String)
    (fr : ⟨"Fr",false,[.var ⟨s,.fresh⟩]⟩ ∈ r.premises)
    {b : Bool} (k : Flow.issues "K" r = b) :
    obs (T := T) ex σ ⟨s,.fresh⟩ =
      (scalar (r.actions.any (fun f => f.name == "InitBeginECDH" || f.name == "RespComputeECDH")),
       fun _ => !b) := by
  apply Prod.ext
  · rw [obs,first]
    exact allocated B.setup valid fire s fr
  · have slot : Flow.allocatedBy "K" b r ⟨s,.fresh⟩ = true := by
      simp [Flow.allocatedBy, fr, k]
    have h := Flow.allocation (ops := fun _ => .arg 0) fire valid B.setup.clean _ slot
    obtain ⟨n,eq⟩ := fire.sorted ⟨s,.fresh⟩
    unfold Exposure.ProjectionFlow.environment at h
    unfold obs
    rw [eq] at h ⊢
    change Flow.marks T ex "K" n = _ at h
    change (fun _ : List Bool => !(Flow.marks T ex "K" n [])) = _
    rw [h]

theorem pub {i r σ} (fire : Execution.Fired T ex i r σ) (s : String) :
    obs (T := T) ex σ ⟨s,.pub⟩ = (literal,empty) := by
  obtain ⟨p,hp⟩ := fire.sorted ⟨s,.pub⟩
  unfold obs
  rw [hp]
  rfl

def Visible (early : Prop) (x : Data) := Public x.1 ∧ (early → Clear x.2)
def Masked (x : Data) := Public x.1 ∧ x.2 [] = true
def Local (x y z : Data) := Share x.1 ∧ Public x.1 ∧ (Share y.1 → Secret z.1)

/-- The prefix and the full execution share one invariant. When the prefix
condition is false, only the permanent DH observation is required of K. -/
def ok (ex : Execution FV PV T.sig.equations) (early : Prop) (f : GFact FV PV T.sig.equations) : Prop :=
  let n := B.n
  let v := fun i : Nat => (f.args[i]?.map (read B ex)).getD (zero,empty)
  match f.name with
  | "In" | "Out" | "K" => Visible early (v 0)
  | "LowEntropy" => False
  | "LowEntropyf1" | "LowEntropyf4" => Public (v 3).1 ∧ (early → (v 2).2 [] = true)
  | "InitBeginECDH" => ((v n).1 []).1 = 1 ∧ Share (left (v (n+1)).1) ∧ Public (left (v (n+1)).1)
  | "InitComputeECDH" | "RespComputeECDH" =>
    ((v (n+2)).1 []).1 = 1 ∧ Share (left (v n).1) ∧ Public (left (v n).1)
  | "InitEndECDH" | "RespEndECDH" | "InitReadySecPE" | "RespReadySecPE" =>
    Local (v n) (v (n+1)) (v (n+2))
  | "InitWaitUserConfirm" | "RespWaitUserConfirm" | "InitWaitUserInout" | "RespWaitUserInout"
  | "InitUserProceed" | "RespUserProceed" => Masked (v 0)
  | "InitSecPESendConfirm1" =>
    Local (v n) (v (n+1)) (v (n+2)) ∧ Masked (v (n+3)) ∧ Masked (v (n+4))
  | "RespSecPESendConfirm1" =>
    Local (v n) (v (n+1)) (v (n+2)) ∧ Masked (v (n+3)) ∧ Masked (v (n+4)) ∧
      (early → Clear (v (n+6)).2)
  | "InitSecPESendRandom1" =>
    ¬early ∧ Local (v n) (v (n+1)) (v (n+2)) ∧ Masked (v (n+3)) ∧ Clear (v (n+6)).2
  | "InitSecPEEndPart1" | "RespSecPEEndPart1" =>
    ¬early ∧ Public (v n).1 ∧ (f.name = "InitSecPEEndPart1" → Secret (v (n+2)).1)
  | "InitSecPESendConfirm2" | "InitSecPESendRandom2" =>
    ¬early ∧ Secret (v (n+2)).1 ∧ Public (v (n+4)).1
  | "RespSecPESendConfirm2" => ¬early ∧ Public (v (n+4)).1
  | "InitEndedStep2" => ¬early ∧ Secret (v (n+2)).1 ∧ Public (v (n+3)).1
  | "RespEndedStep2" => ¬early ∧ Public (v (n+3)).1
  | "InitSendDHKeyCheck" | "InitEndedDHKeyCheck" | "InitSecExpectKeysize" =>
    ¬early ∧ Secret (v (n+2)).1
  | "RespEndedDHKeyCheck" | "RespSecExpectKeysize" => ¬early
  | "InitiatorFinishedSecPairing" => Secret (left (v (n+3)).1)
  | _ => True

abbrev stage := "InitSecPESendConfirm1"

def keeps (ex : Execution FV PV T.sig.equations) (r : Rule) :=
  ∀ i σ, Execution.Fired T ex i r σ → ∀ early : Prop,
    every (ok B ex early) (r.inst _ σ).premises →
    (∀ p ∈ r.premises, p.persistent = false → p.name = stage →
      ¬early ∧ every (ok B ex True) (r.inst _ σ).premises) →
    every (ok B ex early) ((r.inst _ σ).conclusions ++ (r.inst _ σ).actions)

theorem deduction (valid : ex.Valid T.sig T.protocolAndDeductionRules) (r : Rule)
    (hr : r ∈ messageDeductionRules T.sig) : keeps B ex r := by
  rw [B.setup.deduction] at hr
  rcases List.mem_append.mp hr with basic | app
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at basic
    rcases basic with rfl | rfl | rfl | rfl
    · exact fun _ _ _ _ pre _ => ⟨pre.1,trivial⟩
    · exact fun _ _ _ _ pre _ => ⟨pre.1,pre.1,trivial⟩
    · intro i σ fire early _ _
      change Visible early (obs (T := T) ex σ ⟨"x",.fresh⟩) ∧ True
      rw [fresh B valid fire "x" (.head _) (b := true) rfl]
      exact ⟨⟨publicScalar,fun _ _ => rfl⟩,trivial⟩
    · intro i σ fire early _ _
      change Visible early (obs (T := T) ex σ ⟨"x",.pub⟩) ∧ True
      rw [pub fire "x"]
      exact ⟨⟨publicLiteral,fun _ _ => rfl⟩,trivial⟩
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
    intro i σ fire early pre _
    let xs : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
    let M := readout (selected ex) (marks T ex)
    change Visible early (M.eval ((Term.app f.name xs).inst σ)) ∧ True
    rw [Term.inst_app,EquationModel.eval,EquationModel.evalList_eq_map]
    have visible : ∀ x ∈ ((xs.map (Term.inst σ)).map M.eval), Visible early x := by
      rintro _ mem
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
      exact (every_iff _ _).mp pre ((⟨"K",true,[x]⟩ : Fact TheoryTerm).inst _ σ)
        (List.mem_map_of_mem (List.mem_map_of_mem (f := fun t => (⟨"K",true,[t]⟩ : Fact TheoryTerm)) hx))
    refine ⟨⟨publicOp _ _ ?_,fun h => clearOp _ _ (fun x hx => (visible x hx).2 h)⟩,trivial⟩
    rintro _ hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact (visible x hx).1

theorem allRules (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (protocol : ∀ r ∈ T.rules, keeps B ex r) (r : Rule)
    (hr : r ∈ T.protocolAndDeductionRules ++ [freshRule]) : keeps B ex r := by
  rcases List.mem_append.mp hr with normal | fresh
  · rcases List.mem_append.mp normal with prot | ded
    · exact protocol r prot
    · exact deduction B valid r ded
  · obtain rfl := List.mem_singleton.mp fresh
    exact fun _ _ _ _ _ _ => ⟨trivial,trivial⟩

/-- All premises at the unique consumption of the first commitment
satisfy the stronger invariant, by induction on earlier producers. -/
theorem before (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (protocol : ∀ r ∈ T.rules, keeps B ex r)
    (unique : Numeric.Single T ex stage)
    {i r σ} (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (lp : p.persistent = false) (np : p.name = stage) :
    every (ok B ex True) (r.inst _ σ).premises := by
  have prior : ∀ j, j ≤ i → ∀ {s τ}, Execution.Fired T ex j s τ →
      every (ok B ex True) (s.inst _ τ).premises := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro le s τ fired
      apply (every_iff _ _).mpr
      rintro _ mem
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      obtain ⟨ep,hep,ρ,k,lt,producer,eq⟩ := fired.origin valid _ ha
      obtain ⟨q,hq,hmem⟩ := List.mem_flatMap.mp hep
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hmem
      have pre := ih k lt (by omega) producer
      have step := allRules B valid protocol q hq k ρ producer True pre (by
        intro b hb lb nb
        have same := LinearStages.unique unique fire producer hp hb lp lb np nb trivial trivial
        omega)
      rw [← eq]
      exact (every_iff _ _).mp step _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp hz).1))
  exact prior i (Nat.le_refl i) fire

theorem invariant (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (protocol : ∀ r ∈ T.rules, keeps B ex r)
    (unique : Numeric.Single T ex stage)
    {f t} (seen : ex.trace.actionOccursAt f t) : ok B ex False f := by
  refine Execution.valid_action_invariant valid _ ?_ seen
  intro i r σ fire hr pre p hp
  have h : every (ok B ex False) (r.inst _ σ).premises := by
    apply (every_iff _ _).mpr
    rintro _ hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact pre q hq
  have step := allRules B valid protocol r hr i σ fire False h
    (fun q hq lq nq => ⟨id,before B valid protocol unique fire q hq lq nq⟩)
  apply (every_iff _ _).mp step (p.inst _ σ)
  simpa only [Rule.inst,List.map_append] using List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) hp

theorem hidden {tr : Trace FV PV T.sig.equations} (adm : T.IsAdmissibleTrace tr)
    (protocol : ∀ {ex : Execution FV PV T.sig.equations},
      ex.Valid T.sig T.protocolAndDeductionRules → ∀ r ∈ T.rules, keeps B ex r)
    (unique : ∀ {ex : Execution FV PV T.sig.equations},
      ex.Valid T.sig T.protocolAndDeductionRules → T.Admits ex.trace → Numeric.Single T ex stage)
    {f g t u} (finish : tr.actionOccursAt f t) (known : tr.actionOccursAt g u)
    (x : MsgE FV PV T.sig.equations)
    (marked : ∀ ex, ok B ex False f → Secret (left (read B ex x).1))
    (publicKey : ∀ ex, ok B ex False g → Public (read B ex x).1) : False := by
  obtain ⟨⟨ex,valid,rfl⟩,admitted⟩ := adm
  have step := unique valid admitted
  have yes := marked _ (invariant B valid (protocol valid) step finish)
  have no := (publicKey _ (invariant B valid (protocol valid) step known) [false]).2
  exact Bool.noConfusion (yes.symm.trans no)

theorem clearFirst {x y k d : Data} (mark : Masked d)
    (clear : Clear (commit k (combine x (combine y d)))) : Share x.1 ∧ k.2 [] = true := by
  have h := clear []
  change (d.2 [] && !((x.1 []).2 1 && k.2 [])) = false at h
  simpa [mark.2,Share] using h

theorem publicCommit {k x : Data} (m : View) (pk : Public k.1) (px : Public x.1) :
    Public (mac k.1 (branch x.1 m)) := by
  refine publicPair ?_ px
  split <;> first | exact pk | exact publicZero

theorem firstRound {x k : Data} (y d : Data) (early : Prop)
    (share : Share x.1) (px : Public x.1) (mask : Masked k) :
    Visible early (mac k.1 (branch x.1 (branch y.1 d.1)), commit k (combine x (combine y d))) := by
  refine ⟨publicCommit (k := k) (x := x) _ mask.1 px,?_⟩
  intro _ p
  change (d.2 [] && !((x.1 []).2 1 && k.2 [])) = false
  simp [mask.2,show (x.1 []).2 1 = true from share]

end
end Bluetooth.DH.PE

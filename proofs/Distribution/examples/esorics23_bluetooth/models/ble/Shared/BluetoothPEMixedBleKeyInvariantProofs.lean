import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothPEKeyInvariantProofs
import Distribution.examples.esorics23_bluetooth.models.ble.Shared.BluetoothSafetyProofsOOBBle
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiLegPEi.Theory

/-!
The legacy commitment equations relate two inverse operations. Interpret
both as addition modulo two at each projection, leaving the other symbols
as in the secure pairing proof. A clear legacy commitment with a marked
temporary key must therefore have a marked nonce.
-/

namespace Bluetooth.DH.PE.Mixed
open Tamarin.Semantics
open Bluetooth.Channel

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def tag (f : FunctionSymbolName) (xs : List Data) : Bits :=
  match f.text,xs with
  | "low_entropy",a::_ => a.2
  | "c1",a::b::_ | "get_nonce",a::b::_ => fun p => xor (a.2 p) (b.2 p)
  | _,_ => PE.tag f xs

theorem clearOp (f : FunctionSymbolName) (xs : List Data) (h : ∀ x ∈ xs, Clear x.2) :
    Clear (tag f xs) := by
  unfold tag
  split
  · exact h _ (by simp)
  all_goals first
    | exact PE.clearOp f _ h
    | rename_i a b l _
      intro p
      simp [(h a (by simp) p),(h b (by simp) p)]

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

private abbrev base := BluetoothLowEnergyPairing_SecPEiLegPEi.deep

theorem sound (sel : FV → Bool) (marks : FV → Bits) :
    (readout sel marks).Respects base.sig.equations := by
  intro e he σ
  apply Prod.ext
  · rw [first,first]
    exact Bluetooth.DH.Ble.sound sel _ he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals try rfl
  all_goals first
    | funext p; change xor _ (xor _ _) = _; exact (show ∀ x y : Bool, xor x (xor y x) = y by decide) _ _
    | funext p; change xor (xor _ _) _ = _; exact (show ∀ x y : Bool, xor (xor x y) x = y by decide) _ _
    | funext p; change xor _ (xor _ _) = xor (xor _ _) _; exact (Bool.xor_assoc ..).symm
    | funext p; change xor _ _ = xor _ _; exact Bool.xor_comm ..
    | funext p; change xor _ false = _; exact Bool.xor_false ..
    | funext p; change xor _ _ = false; exact Bool.xor_self ..

noncomputable section

structure Config (T : Theory) where
  setup : Setup T
  sound : ∀ sel marks, (readout sel marks).Respects T.sig.equations

variable {T : Theory} (B : Config T) {ex : Execution FV PV T.sig.equations}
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

/-- The prefix and the full execution share one invariant. When the prefix
condition is false, only the permanent DH observation is required of K. -/
def ok (ex : Execution FV PV T.sig.equations) (early : Prop) (f : GFact FV PV T.sig.equations) : Prop :=
  let n := 6
  let v := fun i : Nat => (f.args[i]?.map (read B ex)).getD (zero,empty)
  match f.name with
  | "In" | "Out" | "K" => Visible early (v 0)
  | "LowEntropy" => Public (v 0).1 ∧ ∀ p, (v 0).2 p = true
  | "RespDoLegPairing" => ∀ p, (v 6).2 p = true
  | "RespSentConfirm" =>
    (v 6).2 [] = true ∧ Public (v 7).1 ∧ (early → Clear (v 9).2)
  | "RespSentRandom" => ¬early
  | "LowEntropyf1" | "LowEntropyf4" => Public (v 3).1 ∧ (early → (v 2).2 [] = true)
  | "InitBeginECDH" => ((v n).1 []).1 = 1 ∧ Share (left (v (n+1)).1) ∧ Public (left (v (n+1)).1)
  | "InitComputeECDH" | "RespComputeECDH" =>
    ((v (n+2)).1 []).1 = 1 ∧ Share (left (v n).1) ∧ Public (left (v n).1)
  | "InitEndECDH" | "RespEndECDH" | "InitReadySecPE" | "RespReadySecPE" =>
    Local (v n) (v (n+1)) (v (n+2))
  | "InitWaitUserConfirm" | "RespWaitUserConfirm" | "InitWaitUserInout" | "RespWaitUserInout"
  | "RespUserProceed" => Public (v 0).1 ∧ ∀ p, (v 0).2 p = true
  | "InitUserProceed" => Masked (v 0)
  | "InitSecPESendConfirm1" =>
    Local (v n) (v (n+1)) (v (n+2)) ∧ Masked (v (n+3)) ∧ Masked (v (n+4))
  | "InitSecPESendRandom1" =>
    ¬early ∧ Local (v n) (v (n+1)) (v (n+2)) ∧ Masked (v (n+3)) ∧ Clear (v (n+6)).2
  | "InitSecPEEndPart1" =>
    ¬early ∧ Public (v n).1 ∧ Secret (v (n+2)).1
  | "InitSecPESendConfirm2" | "InitSecPESendRandom2" =>
    ¬early ∧ Secret (v (n+2)).1 ∧ Public (v (n+4)).1
  | "InitEndedStep2" => ¬early ∧ Secret (v (n+2)).1 ∧ Public (v (n+3)).1
  | "InitSendDHKeyCheck" | "InitEndedDHKeyCheck" | "InitSecExpectKeysize" =>
    ¬early ∧ Secret (v (n+2)).1
  | "InitiatorFinishedSecPairing" => Secret (left (v (n+3)).1)
  | _ => True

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


theorem unopened {x y : Bits} (masked : x [] = true)
    (visible : Clear (fun p => xor (x p) (y p))) (nonce : Clear y) : False := by
  have h := visible []
  simp [masked,nonce []] at h

abbrev template (chooseI chooseR interact : Rule) : List Rule :=
  [ base.rules[0], base.rules[1], base.rules[2], base.rules[3], base.rules[4],
    chooseR, chooseI, base.rules[7], base.rules[8], base.rules[9],
    base.rules[10], base.rules[11], base.rules[12], base.rules[13], base.rules[14],
    base.rules[15], base.rules[16], base.rules[17], base.rules[18], base.rules[19],
    base.rules[20], base.rules[21], base.rules[22], base.rules[23], base.rules[24],
    base.rules[25], base.rules[26], base.rules[27], interact, base.rules[29],
    base.rules[30], base.rules[31], base.rules[32], base.rules[33], base.rules[34],
    base.rules[35], base.rules[36] ]

theorem protocol (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {chooseI chooseR interact : Rule} (rules : T.rules = template chooseI chooseR interact)
    (ci : keeps B ex chooseI) (cr : keeps B ex chooseR)
    (action : keeps B ex interact) :
    ∀ r ∈ T.rules, keeps B ex r := by
  intro r hr
  rw [rules] at hr
  repeat' first | exact (List.not_mem_nil hr).elim | obtain rfl | hr := List.mem_cons.mp hr
  · intro _ σ fire early _ _
    let id := obs (T := T) ex σ ⟨"id",.pub⟩
    let cap := obs (T := T) ex σ ⟨"cap",.pub⟩
    change True ∧ Visible early (combine id (combine cap (literal,empty))) ∧ True
    unfold id cap
    rw [pub fire "id",pub fire "cap"]
    exact ⟨trivial,⟨publicPair publicLiteral (publicPair publicLiteral publicLiteral),
      fun _ => clearPair (fun _ => rfl) (clearPair (fun _ => rfl) (fun _ => rfl))⟩,trivial⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact cr
  · exact ci
  · intro _ _ _ _ pre _
    exact ⟨pre.2.1.2,pre.2.1,trivial,pre.2.1,trivial⟩
  · intro _ σ fire early pre _
    have h := fresh B valid fire "nr" (.tail _ (.head _)) (b := false) rfl
    let x := obs (T := T) ex σ ⟨"TK",.msg⟩
    let y := obs (T := T) ex σ ⟨"nr",.fresh⟩
    have pubNonce : Public y.1 := by unfold y; rw [h]; exact publicScalar
    have mask : ∀ p, x.2 p = true := pre.1
    have clear : Clear (fun p => xor (x.2 p) (y.2 p)) := by
      unfold y
      rw [h]
      intro p
      simp [mask p]
    have state := And.intro (mask []) (And.intro pubNonce pre.2.2.1.2)
    exact ⟨state,⟨pubNonce,fun _ => clear⟩,state,trivial⟩
  · intro _ σ _ early pre _
    have late : ¬early := fun h =>
      unopened (x := (obs (T := T) ex σ ⟨"TK",.msg⟩).2)
        (y := (obs (T := T) ex σ ⟨"ni",.msg⟩).2) pre.1.1 (pre.1.2.2 h) (pre.2.1.2 h)
    exact ⟨late,⟨pre.1.2.1,fun h => (late h).elim⟩,late,trivial⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,trivial,⟨publicLiteral,fun _ _ => rfl⟩,trivial,trivial⟩
  · intro _ σ fire early _ _
    have h := fresh B valid fire "is" (.tail _ (.head _)) (b := false) rfl
    let x := obs (T := T) ex σ ⟨"is",.fresh⟩
    let pk : Data := (power literal x.1,empty)
    let good := (x.1 []).1 = 1 ∧ Share pk.1 ∧ Public pk.1
    change good ∧ Visible early (combine pk pk) ∧ good ∧ True
    unfold good pk x
    rw [h]
    exact ⟨⟨rfl,rfl,publicShare⟩,⟨publicPair publicShare publicShare,
      fun _ => clearPair (fun _ => rfl) (fun _ => rfl)⟩,⟨rfl,rfl,publicShare⟩,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1,pre.1,trivial⟩
  · intro _ σ _ _ pre _
    have result := And.intro pre.1.2.1 (And.intro pre.1.2.2
      (shift pre.1.1 (x := (obs (T := T) ex σ ⟨"n",.msg⟩).1)))
    exact ⟨result,trivial,trivial,result,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨trivial,pre.1,trivial⟩
  · intro _ σ fire early pre _
    have h := fresh B valid fire "ni" (.tail _ (.tail _ (.head _))) (b := false) rfl
    have mask : Masked (obs (T := T) ex σ ⟨"ni",.fresh⟩) := by
      rw [h]
      exact ⟨publicScalar,rfl⟩
    have visible := firstRound (x := obs (T := T) ex σ ⟨"pkI",.msg⟩)
      (obs (T := T) ex σ ⟨"pkR",.msg⟩) (obs (T := T) ex σ ⟨"passkey",.msg⟩)
      early pre.1.1 pre.1.2.1 mask
    exact ⟨⟨pre.1,pre.2.1,mask⟩,⟨pre.2.1.1,fun _ => mask.2⟩,visible,trivial⟩
  · intro _ σ _ _ pre gate
    obtain ⟨late,prior⟩ := gate _ (.head _) rfl rfl
    exact ⟨⟨late,pre.1.1,pre.1.2.1,prior.2.1.2 trivial⟩,⟨pre.1.2.2.1,fun h => (late h).elim⟩,trivial⟩
  · intro _ σ _ _ pre _
    obtain ⟨late,localView,mask,clear⟩ := pre.1
    have link := clearFirst (x := obs (T := T) ex σ ⟨"pkR",.msg⟩) (y := obs (T := T) ex σ ⟨"pkI",.msg⟩)
      (k := obs (T := T) ex σ ⟨"nr",.msg⟩) mask clear
    exact ⟨⟨late,localView.2.1,localView.2.2 link.1⟩,trivial⟩
  · intro _ σ fire _ pre _
    have h := fresh B valid fire "ni" (.tail _ (.head _)) (b := false) rfl
    have pk : Public (obs (T := T) ex σ ⟨"ni",.fresh⟩).1 := by rw [h]; exact publicScalar
    have visible := publicCommit (k := obs (T := T) ex σ ⟨"ni",.fresh⟩)
      (x := obs (T := T) ex σ ⟨"pkI",.msg⟩) (branch (obs (T := T) ex σ ⟨"pkR",.msg⟩).1 zero) pk pre.1.2.1
    have late := pre.1.1
    exact ⟨⟨late,pre.1.2.2,pk⟩,⟨publicZero,fun h => (late h).elim⟩,
      ⟨visible,fun h => (late h).elim⟩,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1,⟨pre.1.2.2,fun h => (pre.1.1 h).elim⟩,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1,trivial,pre.1,trivial⟩
  · intro _ _ _ _ pre _
    refine ⟨⟨pre.1.1,?_⟩,trivial,trivial⟩
    intro h
    exact Bool.noConfusion ((pre.1.2 h).symm.trans (pre.2.2.2.1.2 h []))
  · intro _ σ _ _ pre _
    refine ⟨⟨pre.1.1,?_⟩,trivial,trivial⟩
    intro h
    exact (unopened (x := (obs (T := T) ex σ ⟨"passkey",.msg⟩).2)
      (y := (obs (T := T) ex σ ⟨"N",.msg⟩).2) (pre.1.2 []) (pre.2.1.2 h) (pre.2.2.1.2 h)).elim
  · exact fun _ _ _ _ pre _ => ⟨⟨pre.1.1,pre.1.2.1⟩,
      ⟨publicPair publicZero pre.1.2.2,fun h => (pre.1.1 h).elim⟩,trivial,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1,trivial,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨trivial,pre.1,trivial⟩
  · exact fun _ _ _ _ pre _ => ⟨pre.1.2,trivial,⟨publicLiteral,fun h => (pre.1.1 h).elim⟩,pre.1.2,trivial,trivial⟩
  · exact action
  all_goals exact fun _ _ _ _ _ _ => ⟨trivial,trivial⟩

end
end Bluetooth.DH.PE.Mixed

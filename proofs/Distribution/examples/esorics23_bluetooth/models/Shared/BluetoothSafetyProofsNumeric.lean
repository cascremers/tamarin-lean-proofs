import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsOOB
import TamarinDyLean.ProtocolProofs.LinearStages

/-! The numeric comparison commits to both public shares. A second
observation retains the payload of the comparison alongside its DH view.
In particular, equal comparison values have equal observed shares. -/

namespace Bluetooth.DH.Numeric
open Tamarin.Semantics

def payload (f : FunctionSymbolName) (xs : List (View × View)) : View :=
  match f.text,xs with
  | "hmac_sha256",[_,m] | "aes_cmac",[_,m] | "sha256",[m] => m.1
  | "f1",[a,b,_,d] | "f4",[a,b,_,d] | "g2",[a,b,_,d] => branch a.1 (branch b.1 d.1)
  | "g",[a,b,c,d] => branch c.1 (branch a.1 (branch b.1 d.1))
  | "f2",[_,a,b,c,d,e] => branch a.1 (branch b.1 (branch c.1 (branch d.1 e.1)))
  | "f3",[_,a,b,c,d,e,g] | "f6",[_,a,b,c,d,e,g] =>
    branch a.1 (branch b.1 (branch c.1 (branch d.1 (branch e.1 g.1))))
  | _,_ => op f (xs.map Prod.snd)

def comparison (sel : FV → Bool) : EquationModel FV PV (View × View) :=
  ⟨fun n => (scalar (sel n),zero),fun _ => (literal,zero),
    fun f xs => (op f (xs.map Prod.fst),payload f xs)⟩

mutual
theorem first (sel : FV → Bool) (x : Msg FV PV) :
    ((comparison sel).eval x).1 = (model sel).eval x := by
  cases x with
  | fresh | pub => rfl
  | var v => cases v
  | app f xs =>
    rw [EquationModel.eval,EquationModel.eval]
    exact congrArg (op f) (firstList sel xs)
theorem firstList (sel : FV → Bool) (xs : List (Msg FV PV)) :
    ((comparison sel).evalList xs).map Prod.fst = (model sel).evalList xs := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [EquationModel.evalList,List.map_cons,first sel a,firstList sel xs]
end

variable {T : Theory} {ex : Execution FV PV T.sig.equations}

/-- A display is identified by its producer and the conclusion index
within that firing. The linear state leading to this rule is used once. -/
def Displayed (T : Theory) (ex : Execution FV PV T.sig.equations) (r : Rule)
    (x : MsgE FV PV T.sig.equations) :=
  ∃ i σ, Execution.Fired T ex i r σ ∧
    ((r.inst T.sig.equations σ).conclusions[1]?.bind (fun f => f.args[0]?)) = some x

abbrev Single (T : Theory) (ex : Execution FV PV T.sig.equations) (name : String) :=
  LinearStages.Single (T := T) ex name (fun _ => True)

theorem displayUnique {name : String} {r : Rule} (single : Single T ex name)
    {p : Fact TheoryTerm} (mem : p ∈ r.premises) (linear : p.persistent = false) (tag : p.name = name)
    {x y} (a : Displayed T ex r x) (b : Displayed T ex r y) : x = y := by
  obtain ⟨i,σ,f,hx⟩ := a
  obtain ⟨j,τ,g,hy⟩ := b
  obtain rfl := LinearStages.unique single f g mem mem linear linear tag tag trivial trivial
  have eq := f.same.symm.trans g.same
  rw [eq] at hx
  exact Option.some.inj (hx.symm.trans hy)

/-- A setup action, limited to a single time by the pairing restriction,
creates at most one linear state with the selected name. -/
theorem singleSetup (valid : ex.Valid T.sig T.protocolAndDeductionRules) (name event : String)
    (bounded : (T.protocolAndDeductionRules ++ [freshRule]).all (fun r =>
      r.conclusions.countP (·.name == name) ≤ 1) = true)
    (setup : (T.producers name).all (fun ep => ep.1.actions.contains ⟨event,false,[]⟩) = true)
    (once : ∀ i j, ex.trace.actionOccursAt ⟨event,false,[]⟩ i →
      ex.trace.actionOccursAt ⟨event,false,[]⟩ j → i = j) : Single T ex name := by
  apply LinearStages.fromUniqueOutput valid name _ bounded
  intro ep hp eq hq i j σ τ a b _ _
  have ea := (a.firingAt valid).action _ (List.contains_iff_mem.mp (List.all_eq_true.mp setup ep hp))
  have eb := (b.firingAt valid).action _ (List.contains_iff_mem.mp (List.all_eq_true.mp setup eq hq))
  have time := once _ _ ea eb
  exact Nat.succ.inj (show i + 1 = j + 1 by exact_mod_cast time)

theorem singleNext (valid : ex.Valid T.sig T.protocolAndDeductionRules) (input output : String)
    (single : Single T ex input)
    (checked : (T.producers output).all (fun ep =>
      decide (ep.1.conclusions.countP (·.name == output) ≤ 1) &&
      ep.1.premises.any (fun p => !p.persistent && p.name == input)) = true) :
    Single T ex output := by
  apply LinearStages.transfer valid single
  intro ep hp i σ _ _
  have h := List.all_eq_true.mp checked ep hp
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  obtain ⟨bound,p,mem,linear,tag⟩ := h
  exact ⟨bound,p,mem,linear,tag,trivial⟩

end Bluetooth.DH.Numeric

namespace Bluetooth.DH.Numeric
open Tamarin.Semantics
noncomputable section

structure Pairing (T : Theory) where
  setup : Setup T
  sound : ∀ sel, (comparison sel).Respects T.sig.equations
  init : Rule
  resp : Rule
  ble : Bool

variable {T : Theory} (B : Pairing T) {ex : Execution FV PV T.sig.equations}

def width := if B.ble then 6 else 4

def shown (ex : Execution FV PV T.sig.equations) (x : MsgE FV PV T.sig.equations) : View :=
  let v := ((comparison (selected ex)).onClass (B.sound _) x).2
  if B.ble then v else right v

def ok (ex : Execution FV PV T.sig.equations) (f : GFact FV PV T.sig.equations) : Prop :=
  let n := width B
  let field := fun i : Nat => (f.args[i]?.map (value B.setup ex)).getD zero
  let atZero := fun P : MsgE FV PV T.sig.equations → Prop => ∃ c, f.args[0]? = some c ∧ P c
  match f.name with
  | "RespComputeECDH" =>
    (field (n+2) []).1 = 1 ∧ Share (left (field n)) ∧ Public (left (field n))
  | "RespEndECDH" =>
    Share (field n) ∧ (Share (field (n+1)) → Secret (field (n+2))) ∧ Public (field n)
  | "RespSecNCSendConfirm" | "InitSecNCSendRandom" =>
    Share (field n) ∧ (Share (field (n+1)) → Secret (field (n+2))) ∧ Public (field (n+3))
  | "InitNCWaitConfirm" => ∃ c, Displayed T ex B.init c ∧
    (Share (left (right (shown B ex c))) → Secret (field (n+2))) ∧ Public (field (n+3))
  | "RespNCWaitConfirm" => ∃ c, Displayed T ex B.resp c ∧
    (Share (left (shown B ex c)) → Secret (field (n+2))) ∧ Public (field (n+3))
  | "InitWaitUserConfirm" => atZero fun c => Displayed T ex B.init c ∧ Share (left (shown B ex c))
  | "RespWaitUserConfirm" => atZero fun c => Displayed T ex B.resp c ∧ Share (left (right (shown B ex c)))
  | "InitUserProceed" => atZero fun c => Displayed T ex B.init c ∧ Share (left (right (shown B ex c)))
  | "RespUserProceed" => atZero fun c => Displayed T ex B.resp c ∧ Share (left (shown B ex c))
  | _ => good n true true (value B.setup ex) f

def keeps (ex : Execution FV PV T.sig.equations) (r : Rule) :=
  ∀ i σ, Execution.Fired T ex i r σ →
    every (ok B ex) (r.inst _ σ).premises →
    every (ok B ex) ((r.inst _ σ).conclusions ++ (r.inst _ σ).actions)

theorem deduction (valid : ex.Valid T.sig T.protocolAndDeductionRules) (r : Rule)
    (hr : r ∈ messageDeductionRules T.sig) : keeps B ex r := by
  have preserve := preservesDeduction B.setup valid (width B) true true r hr
  rw [B.setup.deduction] at hr
  rcases List.mem_append.mp hr with basic | app
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at basic
    rcases basic with rfl | rfl | rfl | rfl <;> exact preserve
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
    intro i σ fire pre
    apply preserve i σ fire
    apply (every_iff _ _).mpr
    rintro _ h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (every_iff _ _).mp pre ((⟨"K",true,[x]⟩ : Fact TheoryTerm).inst _ σ)
      (List.mem_map_of_mem (List.mem_map_of_mem (f := fun t => (⟨"K",true,[t]⟩ : Fact TheoryTerm)) hx))

theorem safe (valid : ex.Valid T.sig T.protocolAndDeductionRules) (protocol : ∀ r ∈ T.rules, keeps B ex r)
    {f t} (seen : ex.trace.actionOccursAt f t) : ok B ex f := by
  refine Execution.valid_action_invariant valid _ ?_ seen
  intro i r σ fire hr pre p hp
  have step : keeps B ex r := by
    rcases List.mem_append.mp hr with normal | fresh
    · rcases List.mem_append.mp normal with prot | ded
      · exact protocol r prot
      · exact deduction B valid r ded
    · obtain rfl := List.mem_singleton.mp fresh
      exact fun _ _ _ _ => ⟨trivial,trivial⟩
  apply (every_iff _ _).mp (step i σ fire _) (p.inst _ σ)
  · simpa only [Rule.inst,List.map_append] using List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) hp
  · apply (every_iff _ _).mpr
    rintro _ hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact pre q hq

theorem privateKey {tr : Trace FV PV T.sig.equations} (adm : T.IsAdmissibleTrace tr)
    (protocol : ∀ {ex : Execution FV PV T.sig.equations},
      ex.Valid T.sig T.protocolAndDeductionRules → T.Admits ex.trace → ∀ r ∈ T.rules, keeps B ex r)
    {f g t u} (finish : tr.actionOccursAt f t) (known : tr.actionOccursAt g u)
    (x : MsgE FV PV T.sig.equations)
    (marked : ∀ ex, ok B ex f → Secret (left (value B.setup ex x)))
    (publicKey : ∀ ex, ok B ex g → Public (value B.setup ex x)) : False := by
  obtain ⟨⟨ex,valid,rfl⟩,admitted⟩ := adm
  have yes := marked _ (safe B valid (protocol valid admitted) finish)
  have no := (publicKey _ (safe B valid (protocol valid admitted) known) [false]).2
  exact Bool.noConfusion (yes.symm.trans no)

end
end Bluetooth.DH.Numeric

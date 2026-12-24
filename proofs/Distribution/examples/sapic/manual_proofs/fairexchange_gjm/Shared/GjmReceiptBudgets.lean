import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmSessionData
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace GJMLocks.Response
open Tamarin.Semantics IndexedBudget
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

inductive Delivery where | user | abort | resolveA | resolveB deriving DecidableEq, BEq

def live : Delivery → Fields
  | .user => [("State_11111111",6),
      ("State_111111111",6),
      ("State_1111111111",6),
      ("State_111111111111",7),
      ("State_1111111111111",7),
      ("State_11111111111111",7),
      ("State_1111111111111121",7),
      ("State_111111111121",6),
      ("State_1111112111",8),
      ("State_11111121111",8),
      ("State_111111211111",8),
      ("State_11111121111121",8)]
  | .abort => [("State_1111122211",4),
      ("State_11111222111",4),
      ("State_111112221111",4)]
  | .resolveA => [("State_1111122211",4),
      ("State_11111222111",4),
      ("State_111112221111",4)]
  | .resolveB => [("State_111112111",4),
      ("State_1111121111",4),
      ("State_11111211111",4),
      ("State_1111122111",4),
      ("State_11111221111",4)]

def receipts : Delivery → Fields
  | .user => [("State_11111111111111211",8),
      ("State_11111111112111",7),
      ("State_11111111112121",7),
      ("State_1111112111112111",9),
      ("State_1111112111112121",9)]
  | .abort => [("State_11111211",6),
      ("State_11111222111111",4)]
  | .resolveA => [("State_111112211",6),
      ("State_11111222111121",4)]
  | .resolveB => [("State_111112111111",4),
      ("State_111112211111",4),
      ("State_111112221",6)]

theorem balancedReceipts (d : Delivery) : (R ++ [freshRule]).all (balancedOutputs (live d) (receipts d)) = true := by
  cases d <;> decide +kernel

def Pick (H : Run) (d : Delivery) (i : Nat) (x : C) :=
  ∃ hi : i < H.ex.seq.length, ∃ p ∈ (H.ex.seq[i]'hi).1.conclusions, field (receipts d) p = some x

theorem pick {H : Run} {d i r σ x} (f : Fire H.ex i r σ) (p : Tamarin.Semantics.Fact TheoryTerm) (mem : p ∈ r.conclusions)
    (key : field (receipts d) (p.inst E σ) = some x) : Pick H d i x :=
  ⟨f.within,p.inst E σ, f.same ▸ List.mem_map_of_mem mem,key⟩

theorem sameReceipt {H : Run} {d i j x} (a : Pick H d i x) (b : Pick H d j x) : i = j := by
  obtain ⟨hi,p,hp,hx⟩ := a
  obtain ⟨hj,q,hq,hy⟩ := b
  exact uniqueOutput H.valid (live d) (receipts d) (balancedReceipts d) clean x hi hj hp hq hx hy

abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev left (m : M) := atArg 0 m
abbrev right (m : M) := atArg 1 m
abbrev contract (σ : GS) := pair (value σ "A" .pub) (pair (value σ "B" .pub)
  (pair (value σ "TEXT" .pub) (pair (lit "TTP") (value σ "TTP" .pub))))

def delivery (recipient body : M) : Delivery :=
  match recipient,body with
  | .pub _,_ => .user
  | _,.app "sign_u" _ => .abort
  | _,.app "pair" _ => .resolveA
  | _,_ => .resolveB

def agreement (d : Delivery) (body : M) :=
  match d with
  | .abort => left (left body)
  | .resolveA => left (left (left body))
  | .resolveB => left (left (right (left body)))
  | .user => body

abbrev Locked (H : Run) (j : Nat) (ct : M) := ∃ l, Built l ∧ Built ct ∧ Act H.ex "Lock" [l,ct] (tick j)

private theorem beforeLock {H : Run} {i j ct} (l : Locked H i ct) (r : Locked H j ct) (lt : i < j) : False := by
  obtain ⟨x,bx,bc,act⟩ := l
  obtain ⟨y,by_,_,act'⟩ := r
  have outcome := H.adm.2 deep.restrictions[0] (List.getElem_mem ..) H.θ H.sorted x bx ct bc y by_ (tick i) (tick j) ⟨act,act'⟩
  rcases outcome with ((⟨_,u,unlock,rest⟩ | backwards) | equal)
  · have ev : Act H.ex "Unlock" [x,ct] u := unlock.1.1.1.1
    obtain ⟨ep,empty,_⟩ := Execution.fired_of_action (T := deep) H.valid ev
    exact List.not_mem_nil empty
  · have back : j+1 < i+1 := by exact_mod_cast (show tick j < tick i from backwards)
    omega
  · have eq : i+1 = j+1 := by exact_mod_cast (show tick i = tick j from equal)
    omega

theorem oneLock {H : Run} {i j ct} (a : Locked H i ct) (b : Locked H j ct) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (beforeLock a b lt).elim
  · exact eq
  · exact (beforeLock b a gt).elim

/-- A lock carries both the progress identifier of its first request and the fresh
lock identifier used by later requests. The request type selects its identifier. -/
def grant (d : Delivery) (g : GroundRuleInstance FV PV E) : C :=
  let p := g.conclusions.getD 0 ⟨"",false,[]⟩
  let initial : Delivery := match p.name with
    | "State_111112111" => .abort
    | "State_1111122111" => .resolveA
    | _ => .resolveB
  p.args.getD (if initial == d then 7 else 4) (Q (lit "missing"))

def Linked (H : Run) (d : Delivery) (sid ct : M) (x : C) : Prop :=
  if d = .user then x = Q sid else
  ∃ j, ∃ hj : j < H.ex.seq.length, Locked H j ct ∧ x = grant d (H.ex.seq[j]'hj).1

theorem sameLink {H d sid ct x y} (a : Linked H d sid ct x) (b : Linked H d sid ct y) : x = y := by
  by_cases h : d = .user
  · simp only [Linked,h,ite_true] at a b
    exact a.trans b.symm
  · simp only [Linked,h,ite_false] at a b
    obtain ⟨j,hj,l,hx⟩ := a
    obtain ⟨k,hk,r,hy⟩ := b
    obtain rfl := oneLock l r
    exact hx.trans hy.symm

def Accounted (H : Run) (i : Nat) (recipient sid body : M) := (∃ t, Act H.ex "Corrupt" [recipient] t) ∨
  let d := delivery recipient body
  ∃ x, Pick H d i x ∧ Linked H d sid (agreement d body) x

end
end GJMLocks.Response

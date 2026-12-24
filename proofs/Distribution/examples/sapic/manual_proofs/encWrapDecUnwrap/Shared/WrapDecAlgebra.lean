import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.Shared.WrapDecStore

namespace EncWrapDecUnwrap.Store
open Tamarin.Semantics GroundExecution IndexedBudget
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Only the fresh consumption in the key generation step gives a key. -/
def generated (ex : Exe) (x : M) :=
  ∃ i, ∃ hi : i < ex.seq.length, ⟨"Fr",false,[x]⟩ ∈ ex.seq[i].1.premises ∧
    ex.seq[i].1.conclusions.map Fact.name = [state 11]

inductive Tag
  | plain | literal (s : PV) | wrap | dec | pair (x y : Tag) | sealed (x : Tag)

def Tag.Public : Tag → Prop
  | .wrap | .dec => False
  | .sealed x => x = .wrap
  | .pair x y => x.Public ∧ y.Public
  | _ => True

def key : Tag → Tag
  | .pair a _ => a
  | _ => .plain

def att : Tag → Tag
  | .pair _ b => b
  | _ => .plain

def encrypt (x : Tag) : Tag → Tag
  | .wrap => .sealed x
  | _ => x

def decrypt (x : Tag) : Tag → Tag
  | .wrap => match x with | .sealed m => m | _ => .plain
  | _ => x

def op (f : FunctionSymbolName) (xs : List Tag) : Tag :=
  match f.text,xs with
  | "pair",[a,b] => .pair a b
  | "fst",[a] | "key",[a] => key a
  | "snd",[a] | "att",[a] => att a
  | "senc",[a,b] => encrypt a b
  | "sdec",[a,b] => decrypt a b
  | "rep",[a,_] | "check_rep",[a,_] | "get_rep",[a] => a
  | _,_ => .plain

theorem roundtrip (x k : Tag) : decrypt (encrypt x k) k = x := by cases k <;> rfl
theorem key_ok {x : Tag} (h : x.Public) : (key x).Public := by cases x <;> first | exact h.1 | trivial
theorem att_ok {x : Tag} (h : x.Public) : (att x).Public := by cases x <;> first | exact h.2 | trivial
theorem enc_ok {x k : Tag} (h : x.Public) (hk : k.Public) : (encrypt x k).Public := by
  cases k <;> first | exact h | exact False.elim hk
theorem dec_ok {x k : Tag} (h : x.Public) (hk : k.Public) : (decrypt x k).Public := by
  cases k <;> first | exact h | exact False.elim hk

open Classical in
noncomputable def role (ex : Exe) (x : M) : Tag :=
  if assigned ex (state 28) x then .dec else .wrap

open Classical in
noncomputable def model (ex : Exe) : EquationModel FV PV Tag where
  fresh n := if generated ex (cls (.fresh n)) then role ex (cls (.fresh n)) else .plain
  pub := .literal
  app := op

theorem laws (ex : Exe) : (model ex).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | apply roundtrip

noncomputable abbrev view (ex : Exe) := (model ex).onClass (laws ex)
variable {ex : Exe}

theorem fresh_view {x : M} (h : ∃ n, x = cls (.fresh n)) :
    view ex x = @ite Tag (generated ex x) (Classical.propDecidable _) (role ex x) .plain := by
  obtain ⟨n,rfl⟩ := h
  rfl

theorem allocated (ctx : Context ex) {i r σ} (f : Execution.Fired deep ex i r σ)
    (x : M) (fr : ⟨"Fr",false,[x]⟩ ∈ (r.inst E σ).premises) :
    generated ex x ↔ r.conclusions.map Fact.name = [state 11] := by
  have eq : (ex.seq[i]'f.within).1.conclusions.map Fact.name = r.conclusions.map Fact.name := by
    rw [f.same]
    simp [Rule.inst,List.map_map,Function.comp_def,Fact.inst]
  constructor
  · rintro ⟨j,hj,prior,tag⟩
    obtain rfl := ex.fresh_consumers_unique ctx.valid (fun rr hr p hp => bne_iff_ne.mp
      (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x f.within hj (f.same ▸ fr) prior
    exact eq.symm.trans tag
  · exact fun h => ⟨i,f.within,f.same ▸ fr,eq.trans h⟩

theorem ordinary (ctx : Context ex) {i r σ} (f : Execution.Fired deep ex i r σ)
    (x : M) (fr : ⟨"Fr",false,[x]⟩ ∈ (r.inst E σ).premises)
    (other : r.conclusions.map Fact.name ≠ [state 11]) (fresh : ∃ n, x = cls (.fresh n)) :
    (view ex x).Public := by
  rw [fresh_view fresh,ite_eq_right (mt (allocated ctx f x fr).mp other)]
  trivial

def new (ex : Exe) (x : M) := view ex x = role ex x
theorem hidden {x} (h : new ex x) : ¬ (view ex x).Public := by
  rw [h,role]
  split <;> exact id

end EncWrapDecUnwrap.Store

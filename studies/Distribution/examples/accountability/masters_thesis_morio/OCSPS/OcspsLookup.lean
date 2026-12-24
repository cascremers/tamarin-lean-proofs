import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsResponseAlgebra

namespace OCSPS.Accountability
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

structure Context (ex : Exe) where
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  sorted : θ.RespectsSorts deep.sig

def shapeOp (f : FunctionSymbolName) (xs : List M) : M :=
  match f.text,xs with
  | "fst",[.app "pair" [x,_]] | "snd",[.app "pair" [_,x]] => x
  | "id",[.app "pk" [.app "sk" [x]]] => x
  | "sig",[x,_] | "extract",[x] => x
  | "verify_u",_ => truth
  | _,_ => .app f xs
def shape : EquationModel FV PV M := ⟨.fresh,.pub,shapeOp⟩
theorem shapeSound : shape.Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals rfl
def head (x : C) : Option (Sum PV String) :=
  match shape.onClass shapeSound x with | .pub s => some (.inl s) | .app f _ => some (.inr f.text) | _ => none
theorem different {x y : C} (h : x = y) (a b : Option (Sum PV String)) (l : head x = a) (r : head y = b) (ne : a ≠ b) : False :=
  ne (l.symm.trans ((congrArg head h).trans r))

abbrev Seen (ex : Exe) (name : String) (xs : List C) (t : Rat) := ex.trace.actionOccursAt (row name xs) t
abbrev Registered (ex : Exe) (q : C) := ∃ x : M, x.Built deep.sig ∧ Q x = q ∧ ∃ t,
  Seen ex "Insert" [Q (role x (lit "R")),Q truth] t
abbrev Corrupted (ex : Exe) (q : C) := ∃ t, Seen ex "Corrupted" [q] t

theorem trusted {ex q} (ctx : Context ex) (reg : Registered ex q) (bad : Corrupted ex q) : False := by
  obtain ⟨x,built,rfl,j,reg⟩ := reg
  obtain ⟨i,corrupt⟩ := bad
  exact ctx.adm.2 deep.restrictions[0] (.head _) ctx.θ ctx.sorted ⟨x,built,i,j,corrupt,reg⟩

theorem lookup {ex} (ctx : Context ex) (x y : M) (hx : x.Built deep.sig) (hy : y.Built deep.sig) (t : Rat)
    (h : Seen ex "IsIn" [Q x,Q y] t) : ∃ t', t' < t ∧ Seen ex "Insert" [Q x,Q y] t' ∧
      ∀ (u : Rat) (z : M), z.Built deep.sig → Seen ex "Insert" [Q x,Q z] u → u ≤ t' ∨ t < u := by
  obtain ⟨t',⟨insert,before⟩,latest⟩ := ctx.adm.2 deep.restrictions[2] (List.getElem_mem ..) ctx.θ ctx.sorted x hx y hy t h
  refine ⟨t',before,insert,?_⟩
  intro u z hz seen
  rcases latest u z hz seen with (lt|eq)|after
  · exact .inl (Rat.le_of_lt lt)
  · change u = t' at eq
    exact .inl (eq ▸ Rat.le_refl)
  · exact .inr after

theorem roleLookup {ex i σ} (ctx : Context ex) (fire : Fire ex i (ruleAt 27) σ) : Registered ex (Q (ident (V σ "pk_R.1"))) := by
  let x := ident (V σ "pk_R.1")
  let y := V σ "is_r.1"
  have built (j : Nat) (hj : j < 2) : ((TArg 27 j).inst σ).Built deep.sig := by
    apply deep.built_term (by intro h; contradiction) fire.sorted
    match j,hj with | 0,_ | 1,_ => decide +kernel
  obtain ⟨t,_,ins,_⟩ := lookup ctx (role x (lit "R")) y (built 0 (by decide)) (built 1 (by decide)) (tick i)
    ((fire.firingAt ctx.valid).action (act0 27) (.head _))
  obtain ⟨ep,found,τ,u,made,_,same⟩ := Execution.fired_of_action (T := deep) ctx.valid ins
  change ep ∈ [(ruleAt 7,act0 7),(ruleAt 48,act0 48),(ruleAt 49,act0 49),(ruleAt 69,act0 69),(ruleAt 77,act0 77),(ruleAt 88,act0 88)] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have raw : field 0 _ = Q (role x (lit "R")) := congrArg (field 0) same
  · have eq : Q (P τ "x.1") = Q x := (pairParts (pairParts raw).2).1
    obtain ⟨a,value⟩ := made.sorted (pv "x.1")
    have built : (P τ "x.1").Built deep.sig := by change (τ (pv "x.1")).Built deep.sig; rw [value]; exact .pub _
    exact ⟨P τ "x.1",built,eq,tick u,(made.firingAt ctx.valid).action (act0 7) (.head _)⟩
  · have eq := (pairParts (pairParts raw).2).2
    exact (different eq (some (.inl "S".toUTF8)) (some (.inl "R".toUTF8)) rfl rfl (by decide)).elim
  · exact (different (pairParts raw).1 (some (.inl "cert_status".toUTF8)) (some (.inl "roles".toUTF8)) rfl rfl (by decide)).elim
  · exact (different (pairParts raw).1 (some (.inl "cert_status".toUTF8)) (some (.inl "roles".toUTF8)) rfl rfl (by decide)).elim
  · exact (different raw (some (.inl "time".toUTF8)) (some (.inr "pair")) rfl rfl (by decide)).elim
  · exact (different raw (some (.inl "time".toUTF8)) (some (.inr "pair")) rfl rfl (by decide)).elim

end
end OCSPS.Accountability

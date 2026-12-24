import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlVotes

namespace Scytl_Voting_System.Safety.Check
open Tamarin.Semantics
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

abbrev Atom (x : M) := ∃ n, x = Term.fresh n
abbrev Global (ctx : Context) (g : M) := Atom g ∧ ∃ i σ, IsFire ctx.ex i R[5] σ ∧ g = X σ "globalCGKP.1"
abbrev Voter (ctx : Context) (id : M) := Atom id ∧ ∃ i σ, IsFire ctx.ex i R[47] σ ∧ id = X σ "eid.1"
abbrev Session (ctx : Context) (g j : M) := Setup ctx g j ∧ Global ctx g

def Allowed (ctx : Context) (k x : M) := ∀ g j a, Session ctx g j → k = key g →
  (∀ t, x = weight (key (honest a)) (vote t) → t = j) ∧
  (x = weight (key (honest a)) (auth (honest a)) → Recorded ctx (honest a) g j)

-- The only extractable fields of a term carry their own provenance.
-- Honest receipt codes certify the choice, and final codes certify a vote.
def Safe (ctx : Context) : M → Prop
  | .app "pair" [x,y] => Safe ctx x ∧ Safe ctx y
  | .app "sign_u" [_,x] | .app "enc" [_,x,_] | .app "w" [_,x] => Safe ctx x
  | .app "pub" [.app "sk" [x]] => Safe ctx x
  | .app "sk" [x] => Safe ctx x ∧ ¬ Global ctx x
  | .app "cc" [id] => ∀ g j, Session ctx g j → ∀ b, id = honest b → Confirmed ctx id g j
  | .app "f" [k,x] => Allowed ctx k x
  | _ => True

variable {ctx : Context} {k x y p r id g j : M}

theorem parts (a : Safe ctx (pair x y)) : Safe ctx x ∧ Safe ctx y := a
theorem payload (a : Safe ctx (signed k x)) : Safe ctx x := a
theorem plaintext (a : Safe ctx (.app "enc" [p,x,r])) : Safe ctx x := a
theorem unweight (a : Safe ctx (weight k x)) : Safe ctx x := a
theorem secret (a : Safe ctx (key x)) : Safe ctx x ∧ ¬ Global ctx x := a
theorem identify (a : Safe ctx (pkey (key x))) : Safe ctx x := a

theorem published (a : Safe ctx k) : Safe ctx (pkey k) := by
  by_cases h : ∃ x, k = key x
  · obtain ⟨x,rfl⟩ := h
    exact (secret a).1
  · unfold pkey
    rw [Safe]
    all_goals try exact True.intro
    all_goals try (intros; exact absurd (Term.app.inj (by assumption)).1 (by decide +kernel))
    intro x e
    exact h ⟨x,(List.cons.inj (Term.app.inj e).2).1⟩

theorem publicCode (a : Safe ctx k) (x : M) : Safe ctx (code k x) := by
  intro g j b session eq
  subst k
  exact ((secret a).2 session.2).elim

theorem destruct {f : FunctionSymbolName} {xs : List M}
    (hs : ∀ x ∈ xs, Safe ctx x)
    (other : Safe ctx (.app f xs)) : Safe ctx (reduce f xs) := by
  unfold reduce
  split
  all_goals try split
  all_goals try exact other
  all_goals try exact True.intro
  · exact (parts (hs _ (.head _))).1
  · exact (parts (hs _ (.head _))).2
  · exact payload (hs _ (.tail _ (.head _)))
  · exact plaintext (hs _ (.tail _ (.head _)))
  · exact identify (hs _ (.head _))
  · exact payload (hs _ (.head _))
  · exact unweight (hs _ (.head _))
  · have safe := hs _ (.head _)
    exact safe

theorem challenge (h : Session ctx g j) (id : M) : Safe ctx (rc g id j) := by
  intro u v a h' _
  obtain ⟨rfl,rfl⟩ := unique h.1 h'.1
  constructor
  · intro t eq
    exact (List.cons.inj (Term.app.inj (List.cons.inj (List.cons.inj (Term.app.inj eq).2).2).1).2).1.symm
  · intro eq
    have e := (List.cons.inj (List.cons.inj (Term.app.inj eq).2).2).1
    exact absurd (Term.app.inj e).1 (by decide +kernel)

theorem finalCode (h : Session ctx g j) (done : Recorded ctx id g j) : Safe ctx (fc g id) := by
  intro u v a h' _
  obtain ⟨rfl,rfl⟩ := unique h.1 h'.1
  constructor
  · intro t eq
    have e := (List.cons.inj (List.cons.inj (Term.app.inj eq).2).2).1
    exact absurd (Term.app.inj e).1 (by decide +kernel)
  · intro eq
    have e := (List.cons.inj (Term.app.inj (List.cons.inj (Term.app.inj eq).2).1).2).1
    exact e ▸ done

theorem confirmed (h : Session ctx g j) (a : Confirmed ctx id g j) : Safe ctx (auth id) := by
  intro u v h' _ _
  obtain ⟨rfl,rfl⟩ := unique h.1 h'.1
  exact a

theorem returnMatch (h : Session ctx g j) {a t} (ok : Safe ctx (rc g (honest a) t)) : t = j :=
  (ok g j a h rfl).1 t rfl

end Scytl_Voting_System.Safety.Check

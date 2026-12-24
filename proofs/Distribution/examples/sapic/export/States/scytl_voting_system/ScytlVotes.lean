import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlNorm

namespace Scytl_Voting_System.Safety.Check
open Tamarin.Semantics
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

structure Context where
  ex : Exe
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  ht : θ.RespectsSorts deep.sig

noncomputable abbrev X (σ : GS) (s : String) := norm (val σ s)

abbrev Event (ctx : Context) (name : String) (xs : List M) :=
  ∃ t, ctx.ex.trace.actionOccursAt ⟨name,false,xs.map Q⟩ t

abbrev Confirmed (ctx : Context) (id g j : M) :=
  Event ctx "Confirmed" [id,key g,j]

abbrev box (c w ec pk z : M) := pair c (pair w (pair ec (pair pk z)))
abbrev rc (g id j : M) := code (key g) (weight (key id) (vote j))
abbrev fc (g id : M) := code (key g) (weight (key id) (auth id))

def ValidBallot (p id j c w ec pk z : M) :=
  ∃ r ec', Built r ∧ Built ec' ∧ pk = pkey (key id) ∧ c = cipher p (vote j) r ∧
    w = weight (key id) (vote j) ∧ ValidCut p (key id) (vote j) r ec ∧
    z = proof p (key id) c ec' w r ∧ ValidCut p (key id) (vote j) r ec'

def Recorded (ctx : Context) (id g j : M) :=
  ∃ p k c w ec pk z, Built p ∧ Built k ∧ Built c ∧ Built w ∧ Built ec ∧ Built pk ∧ Built z ∧
    Built (fc g id) ∧ ValidBallot p id j c w ec pk z ∧
    Event ctx "HasVoted" [p,key g,k,id,box c w ec pk z,fc g id,signed k (fc g id)]

-- The single linear setup fixes both the global code key and the choice
-- used by the server to check a return code.
def Setup (ctx : Context) (g j : M) := ∃ i σ, IsFire ctx.ex i R[16] σ ∧
  g = X σ "globalCGKP.1" ∧ j = X σ "j.1"

variable {ctx : Context} {g j g' j' : M}

theorem unique (a : Setup ctx g j) (b : Setup ctx g' j') : g = g' ∧ j = j' := by
  obtain ⟨m,ρ,f,rfl,rfl⟩ := a
  obtain ⟨n,π,h,rfl,rfl⟩ := b
  have eq := LinearStages.unique (T := deep) (setup ctx.valid ctx.adm ctx.θ ctx.ht) f h
    (p := R[16].premises[0]) (q := R[16].premises[0]) (.head _) (.head _) rfl rfl rfl rfl trivial trivial
  subst n
  have same := f.same.symm.trans h.same
  let field := fun i (r : GroundRuleInstance FV PV E) =>
    (r.conclusions.head?.map Fact.args).getD [] |>.getD i (Q (.pub "0".toUTF8))
  exact ⟨congrArg view (congrArg (field 2) same),congrArg view (congrArg (field 3) same)⟩

open Classical in
theorem verify {p id j c w ec pk z : M} (hp : pk = pkey (key id))
    (ok : reduce "verifP" [p,pkey (key id),c,ec,w,z] = yes)
    (hw : w = weight (key id) (vote j)) (hc : Built c) (hz : Built z) :
    ValidBallot p id j c w ec pk z := by
  change (if Accepts [p,pkey (key id),c,ec,w,z] then yes else _) = yes at ok
  split at ok
  · rename_i h
    obtain ⟨p',k,x,r,a,b,eq,ha,hb⟩ := h
    simp only [List.cons.injEq,pkey,Term.app.injEq] at eq
    obtain ⟨rfl,⟨_,hk,_⟩,rfl,rfl,rfl,rfl,_⟩ := eq
    subst k
    have same := (List.cons.inj (List.cons.inj (Term.app.inj hw).2).2).1
    subst x
    exact ⟨r,b,sub hc _ (.tail _ (.tail _ (.head _))),
      sub hz _ (.tail _ (.tail _ (.tail _ (.head _)))),hp,rfl,rfl,ha,rfl,hb⟩
  · exact absurd (Term.app.inj ok).1 (by decide +kernel : ("verifP" : FunctionSymbolName) ≠ "true")

end Scytl_Voting_System.Safety.Check

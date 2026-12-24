import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnNormal

namespace TPM_DAA_JoinQuote_with_fix_noBSN.Unforgeable
open Tamarin.Semantics
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev V (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev Pub (σ : GS) (s : String) := σ ⟨s,.pub⟩
abbrev Fr (σ : GS) (s : String) := σ ⟨s,.fresh⟩
noncomputable abbrev X (σ : GS) (s : String) := norm (V σ s)
noncomputable abbrev P (σ : GS) (s : String) := norm (Pub σ s)
noncomputable abbrev F (σ : GS) (s : String) := norm (Fr σ s)
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev ek (x : M) : M := .app "pk" [.app "KDF_EK" [x]]
abbrev Built (x : M) := x.Built deep.sig
abbrev Act (ex : Exe) (name : String) (xs : List M) (t : Rat) :=
  ex.trace.actionOccursAt ⟨name,false,xs.map Q⟩ t

structure Context where
  ex : Exe
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  ht : θ.RespectsSorts deep.sig
  i : Nat
  σ : GS
  derived : Fire ex i R[11] σ
  secure : ∀ t, ¬ Act ex "KeyReveal" [lit "TPM_DAAReveal_pke",ek (F σ "TPM_EK_Seed")] t

noncomputable abbrev tpm (ctx : Context) := P ctx.σ "PS"
noncomputable abbrev host (ctx : Context) := P ctx.σ "AS"
noncomputable abbrev pke (ctx : Context) := ek (F ctx.σ "TPM_EK_Seed")
noncomputable abbrev secret (ctx : Context) := F ctx.σ "f"

variable {ctx : Context} {i j : Nat} {r : Rule} {σ : GS} {x y z a b : M}

theorem atom (f : Fire ctx.ex i r σ) (s : String) : ∃ n, F σ s = Term.fresh n := by
  obtain ⟨n,h⟩ := f.sorted ⟨s,.fresh⟩
  unfold F Fr
  rw [h]
  exact ⟨n,rfl⟩

theorem clean : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

theorem sameNonce (f : Fire ctx.ex i r σ) (s : String)
    (fr : ⟨"Fr",false,[Q (Fr σ s)]⟩ ∈ (r.inst E σ).premises) (eq : F σ s = secret ctx) :
    r.inst E σ = R[11].inst E ctx.σ := by
  have same : Q (Fr σ s) = Q (Fr ctx.σ "f") :=
    (classNorm _).symm.trans ((congrArg Q eq).trans (classNorm _))
  have g := ctx.derived
  have ij := ctx.ex.fresh_consumers_unique ctx.valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) (Q (Fr σ s)) f.within g.within
    (f.same ▸ fr) (by rw [same,g.same]; exact .tail _ (.tail _ (.head _)))
  subst i
  exact f.same.symm.trans g.same

theorem known (ctx : Context) : ∃ n, secret ctx = Term.fresh n := atom (ctx := ctx) ctx.derived "f"

theorem event (name : String) (xs : List C)
    (seen : ctx.ex.trace.actionOccursAt ⟨name,false,xs⟩ (tick i)) :
    Act ctx.ex name (xs.map view) (tick i) := by
  have eq : (xs.map view).map Q = xs := by
    clear seen
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.map_cons,reify,ih]
  unfold Act
  rw [eq]
  exact seen

abbrev Started (ctx : Context) (name : String) (x : M) :=
  Built x ∧ norm x = x ∧ ∃ t, Act ctx.ex name [x] t

def Bound (ctx : Context) (a b : M) :=
  Started ctx "TPM_Init" a ∧ Started ctx "Host_Init" b ∧
  ∃ c, Started ctx "Issuer_Init" c ∧ ∃ t, Act ctx.ex "Bind" [a,b,c] t

abbrev Linked (ctx : Context) (a b : M) := Bound ctx a b ∨ Bound ctx b a

theorem disjoint (h : Bound ctx x y) (k : Bound ctx z x) : False := by
  obtain ⟨⟨hx,_,i,a⟩,_,c,⟨hc,_,j,d⟩,_⟩ := h
  obtain ⟨_,⟨_,_,l,b⟩,_⟩ := k
  have neq := ctx.adm.2 deep.restrictions[4] (List.getElem_mem ..) ctx.θ ctx.ht
    x hx x hx c hc l i j ⟨b,a,d⟩
  exact neq.1 (EqE.refl _)

theorem oneHost (h : Bound ctx x y) (k : Bound ctx x z) : y = z := by
  obtain ⟨⟨hx,_⟩,⟨_,hy,_⟩,a,_,i,first⟩ := h
  obtain ⟨_,⟨_,hz,_⟩,b,_,j,second⟩ := k
  have once := ctx.adm.2 deep.restrictions[3] (List.getElem_mem ..) ctx.θ ctx.ht x hx
  have eq : i = j := IndexedBudget.uniqueFromAction (T := deep)
    [("TPM_Initialised",0)] [("Bind",0)] "TPM_Init"
    (by decide +kernel) (by decide +kernel) ctx.adm.1 (Q x)
    (fun p q hp hq => once p q ⟨hp,hq⟩) rfl rfl first second
  subst j
  obtain ⟨ep,he,σ,l,f,rfl,u⟩ := Execution.fired_of_action (T := deep) ctx.valid
    (f := ⟨"Bind",false,[Q x,Q y,Q a]⟩) (time := i) first
  obtain ⟨ep',he',τ,n,g,eq,v⟩ := Execution.fired_of_action (T := deep) ctx.valid
    (f := ⟨"Bind",false,[Q x,Q z,Q b]⟩) (time := tick l) second
  change ep ∈ [(R[7],R[7].actions[0])] at he
  change ep' ∈ [(R[7],R[7].actions[0])] at he'
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := List.mem_singleton.mp he'
  have e : l = n := Nat.add_right_cancel (by exact_mod_cast eq : l+1=n+1)
  subst n
  have arg := congrArg (fun r : GroundRuleInstance FV PV E => r.actions.head?) (f.same.symm.trans g.same)
  have both : (R[7].actions[0].inst E σ) = (R[7].actions[0].inst E τ) := Option.some.inj arg
  have cls : Q y = Q z := (List.cons.inj (List.cons.inj
    (congrArg Fact.args (u.symm.trans (both.trans v)))).2).1
  exact hy.symm.trans ((congrArg view cls).trans hz)

theorem oneTpm (h : Bound ctx y x) (k : Bound ctx z x) : y = z := by
  obtain ⟨⟨_,hy,_⟩,⟨hx,_⟩,a,_,i,first⟩ := h
  obtain ⟨⟨_,hz,_⟩,_,b,_,j,second⟩ := k
  have once := ctx.adm.2 deep.restrictions[2] (List.getElem_mem ..) ctx.θ ctx.ht x hx
  have eq : i = j := IndexedBudget.uniqueFromAction (T := deep)
    [("Host_Initialised",0)] [("Bind",1)] "Host_Init"
    (by decide +kernel) (by decide +kernel) ctx.adm.1 (Q x)
    (fun p q hp hq => once p q ⟨hp,hq⟩) rfl rfl first second
  subst j
  obtain ⟨ep,he,σ,l,f,rfl,u⟩ := Execution.fired_of_action (T := deep) ctx.valid
    (f := ⟨"Bind",false,[Q y,Q x,Q a]⟩) (time := i) first
  obtain ⟨ep',he',τ,n,g,eq,v⟩ := Execution.fired_of_action (T := deep) ctx.valid
    (f := ⟨"Bind",false,[Q z,Q x,Q b]⟩) (time := tick l) second
  change ep ∈ [(R[7],R[7].actions[0])] at he
  change ep' ∈ [(R[7],R[7].actions[0])] at he'
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := List.mem_singleton.mp he'
  have e : l = n := Nat.add_right_cancel (by exact_mod_cast eq : l+1=n+1)
  subst n
  have arg := congrArg (fun r : GroundRuleInstance FV PV E => r.actions.head?) (f.same.symm.trans g.same)
  have both : (R[7].actions[0].inst E σ) = (R[7].actions[0].inst E τ) := Option.some.inj arg
  have cls : Q y = Q z := (List.cons.inj
    (congrArg Fact.args (u.symm.trans (both.trans v)))).1
  exact hy.symm.trans ((congrArg view cls).trans hz)

theorem partner (h : Linked ctx x y) (k : Linked ctx x z) : y = z := by
  rcases h with h | h <;> rcases k with k | k
  · exact oneHost h k
  · exact (disjoint h k).elim
  · exact (disjoint k h).elim
  · exact oneTpm h k

end TPM_DAA_JoinQuote_with_fix_noBSN.Unforgeable

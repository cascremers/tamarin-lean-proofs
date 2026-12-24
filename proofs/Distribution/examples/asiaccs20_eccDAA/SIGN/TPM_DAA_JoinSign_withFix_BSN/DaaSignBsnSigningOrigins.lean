import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnJoinChallenges

namespace TPM_DAA_JoinSign_withFix_BSN.Unforgeable
open Tamarin.Semantics JoinBase JoinSecurity
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
variable {ctx : Context} {i j : Nat} {σ τ : GS} {x y z a b : M}

abbrev Started (ctx : Context) (name : String) (x : M) :=
  Built x ∧ norm x = x ∧ ∃ t, Act ctx.ex name [x] t

def Bound (ctx : Context) (a b : M) :=
  Started ctx "TPM_Init" a ∧ Started ctx "Host_Init" b ∧
  ∃ c, Started ctx "Issuer_Init" c ∧ ∃ t, Act ctx.ex "Bind" [a,b,c] t

abbrev Linked (ctx : Context) (a b : M) := Bound ctx a b ∨ Bound ctx b a

theorem disjoint (h : Bound ctx x y) (k : Bound ctx z x) : False := by
  obtain ⟨⟨hx,_,i,a⟩,_,c,⟨hc,_,j,d⟩,_⟩ := h
  obtain ⟨_,⟨_,_,l,b⟩,_⟩ := k
  have neq := ctx.adm.2 deep.restrictions[5] (List.getElem_mem ..) ctx.θ ctx.ht
    x hx x hx c hc l i j ⟨b,a,d⟩
  exact neq.1 (EqE.refl _)

theorem oneHost (h : Bound ctx x y) (k : Bound ctx x z) : y = z := by
  obtain ⟨⟨hx,_⟩,⟨_,hy,_⟩,a,_,i,first⟩ := h
  obtain ⟨_,⟨_,hz,_⟩,b,_,j,second⟩ := k
  have once := ctx.adm.2 deep.restrictions[4] (List.getElem_mem ..) ctx.θ ctx.ht x hx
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
  have once := ctx.adm.2 deep.restrictions[3] (List.getElem_mem ..) ctx.θ ctx.ht x hx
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

abbrev Issued (ctx : Context) (p k f : M) :=
  f = secret ctx → p = tpm ctx ∧ k = pke ctx ∧ Linked ctx p (host ctx)

theorem issuing (f : Fire ctx.ex i R[11] σ) (link : Linked ctx (P σ "AS") (P σ "PS")) :
    Issued ctx (P σ "PS") (ek (F σ "TPM_EK_Seed")) (F σ "f") := by
  intro eq
  have same := sameNonce (ctx := ctx) f "f" (.tail _ (.tail _ (.head _))) eq
  let field := fun n (s : GroundRuleInstance FV PV E) =>
    view ((s.actions[1]?.map Fact.args).getD [] |>.getD n (Q (lit "missing")))
  have hostEq : P σ "AS" = host ctx := congrArg (field 1) same
  rw [hostEq] at link
  exact ⟨congrArg (field 0) same,congrArg (field 2) same,link.symm⟩

abbrev rand (σ : GS) := F σ "r_cv1"
abbrev salt (σ : GS) := nonce (F σ "rnd_n_M")
abbrev hash (n c : M) : M := .app "H_n_2" [n,c]
abbrev digest (m a b c d j k l e : M) : M := .app "H_k_1" [.app "H_k_9" [m,a,b,c,d,j,k,l,e]]
abbrev point (r b : M) : M := .app "E_S" [r,b]
abbrev nonceHash (σ : GS) := hash (salt σ) (X σ "c_tpm")
abbrev scalar (σ : GS) := response (rand σ) (nonceHash σ) (F σ "f")

-- The TPM carries the commitment randomness through two linear ticket facts.
theorem oneSigner (f : Fire ctx.ex i R[38] σ) (g : Fire ctx.ex j R[38] τ)
    (same : rand σ = rand τ) : i = j := by
  let select := fun xs : List C => view (xs.getD 4 (Q (lit "missing"))) = rand σ
  have one : LinearStages.Single (T := deep) ctx.ex "TPM_Commit_RCV1" select := by
    refine LinearStages.transfer (T := deep) ctx.valid
      (LinearStages.fresh (T := deep) ctx.valid clean (Q (rand σ))) ?_
    intro ep he l ρ _ eq
    change ep ∈ [(R[34],R[34].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[34].premises[3],List.getElem_mem ..,rfl,rfl,?_⟩
    change rand ρ = rand σ at eq
    exact congrArg (fun q => [q]) ((classNorm _).symm.trans (congrArg Q eq))
  have two : LinearStages.Single (T := deep) ctx.ex "TPM_c_tkt" select := by
    refine LinearStages.transfer (T := deep) ctx.valid one ?_
    intro ep he l ρ _ eq
    change ep ∈ [(R[36],R[36].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel,R[36].premises[2],List.getElem_mem ..,rfl,rfl,eq⟩
  exact LinearStages.unique (T := deep) two f g
    (p := R[38].premises[2]) (q := R[38].premises[2]) (List.getElem_mem ..) (List.getElem_mem ..)
    rfl rfl rfl rfl rfl same.symm

theorem sameSalt (f : Fire ctx.ex i R[38] σ) (g : Fire ctx.ex j R[38] τ)
    (same : salt σ = salt τ) : i = j := by
  have eq : Q (Fr σ "rnd_n_M") = Q (Fr τ "rnd_n_M") :=
    (classNorm _).symm.trans ((congrArg Q (congrArg lhs same)).trans (classNorm _))
  exact ctx.ex.fresh_consumers_unique ctx.valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) (Q (Fr σ "rnd_n_M")) f.within g.within
    (by rw [f.same]; exact .tail _ (.tail _ (.tail _ (.head _))))
    (by rw [eq,g.same]; exact .tail _ (.tail _ (.tail _ (.head _))))

abbrev commitSelect (r : M) (xs : List C) :=
  let m := view (xs.getD 2 (Q (lit "missing")))
  endTag m = "ret_TPM2_Commit_rand".toUTF8 ∧ lhs (lhs (rhs (rhs m))) = r

-- The third component of the commitment reply is E_S. Its first argument
-- identifies the single channel message consumed by the host.
theorem oneRequest (f : Fire ctx.ex i R[35] σ) (g : Fire ctx.ex j R[35] τ)
    (same : lhs (X σ "E") = lhs (X τ "E")) : i = j := by
  let r := lhs (X σ "E")
  have one : LinearStages.Single (T := deep) ctx.ex "Out_S" (commitSelect r) := by
    refine LinearStages.transfer (T := deep) ctx.valid
      (LinearStages.fresh (T := deep) ctx.valid clean (Q r)) ?_
    intro ep he l ρ _ eq
    change ep ∈ [(R[7],R[7].conclusions[0]), (R[8],R[8].conclusions[0]), (R[10],R[10].conclusions[0]), (R[11],R[11].conclusions[0]), (R[15],R[15].conclusions[0]), (R[16],R[16].conclusions[0]), (R[17],R[17].conclusions[0]), (R[18],R[18].conclusions[0]), (R[19],R[19].conclusions[0]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0]), (R[22],R[22].conclusions[0]), (R[25],R[25].conclusions[0]), (R[26],R[26].conclusions[0]), (R[32],R[32].conclusions[0]), (R[34],R[34].conclusions[0]), (R[35],R[35].conclusions[0]), (R[36],R[36].conclusions[0]), (R[37],R[37].conclusions[0]), (R[38],R[38].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd eq.1 (of_decide_eq_true rfl)
    refine ⟨by decide +kernel,R[34].premises[3],List.getElem_mem ..,rfl,rfl,?_⟩
    exact congrArg (fun q => [q]) ((classNorm _).symm.trans (congrArg Q eq.2))
  have two : LinearStages.Single (T := deep) ctx.ex "Sec" (commitSelect r) := by
    refine LinearStages.transfer (T := deep) ctx.valid one ?_
    intro ep he l ρ _ eq
    change ep ∈ [(R[0],R[0].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel,R[0].premises[0],List.getElem_mem ..,rfl,rfl,eq⟩
  have three : LinearStages.Single (T := deep) ctx.ex "In_S" (commitSelect r) := by
    refine LinearStages.transfer (T := deep) ctx.valid two ?_
    intro ep he l ρ _ eq
    change ep ∈ [(R[1],R[1].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel,R[1].premises[0],List.getElem_mem ..,rfl,rfl,eq⟩
  exact LinearStages.unique (T := deep) three f g
    (p := R[35].premises[0]) (q := R[35].premises[0]) (.head _) (.head _)
    rfl rfl rfl rfl ⟨rfl,rfl⟩ ⟨rfl,same.symm⟩

end
end TPM_DAA_JoinSign_withFix_BSN.Unforgeable

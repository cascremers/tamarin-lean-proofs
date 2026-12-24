import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnJoinPlatform

namespace TPM_DAA_JoinSign_withFix_BSN.SignFrame
open Tamarin.Semantics JoinBase JoinSecurity
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev History := Run
variable {ctx : History} {i j : Nat} {r : Rule} {σ τ : GS} {x y z p h k t : M}

/- The common registration proof uses the single-host and single-TPM restrictions.
   The BSN model has one additional restriction on unlinked signatures. -/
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

abbrev Started (ctx : History) (name : String) (x : M) :=
  Built x ∧ norm x = x ∧ ∃ t, Act ctx.ex name [x] t

def Bound (ctx : History) (a b : M) :=
  Started ctx "TPM_Init" a ∧ Started ctx "Host_Init" b ∧
  ∃ c, Started ctx "Issuer_Init" c ∧ ∃ t, Act ctx.ex "Bind" [a,b,c] t

abbrev Linked (ctx : History) (a b : M) := Bound ctx a b ∨ Bound ctx b a

theorem disjoint (h : Bound ctx x y) (k : Bound ctx z x) : False := by
  obtain ⟨⟨hx,_,i,a⟩,_,c,⟨hc,_,j,d⟩,_⟩ := h
  obtain ⟨_,⟨_,_,l,b⟩,_⟩ := k
  have neq := ctx.adm.2 deep.restrictions[5] (List.getElem_mem ..) ctx.θ ctx.sorted
    x hx x hx c hc l i j ⟨b,a,d⟩
  exact neq.1 (EqE.refl _)

theorem oneHost (h : Bound ctx x y) (k : Bound ctx x z) : y = z := by
  obtain ⟨⟨hx,_⟩,⟨_,hy,_⟩,a,_,i,first⟩ := h
  obtain ⟨_,⟨_,hz,_⟩,b,_,j,second⟩ := k
  have once := ctx.adm.2 deep.restrictions[4] (List.getElem_mem ..) ctx.θ ctx.sorted x hx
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
  have once := ctx.adm.2 deep.restrictions[3] (List.getElem_mem ..) ctx.θ ctx.sorted x hx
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

theorem started (f : Fire ctx.ex i r σ) (s name : String)
    (action : Act ctx.ex name [Pub σ s] (tick i)) : Started ctx name (P σ s) := by
  obtain ⟨p,h⟩ := f.sorted ⟨s,.pub⟩
  unfold P Pub
  rw [h]
  refine ⟨.pub _,rfl,tick i,?_⟩
  unfold Pub at action
  rw [h] at action
  exact action

theorem bound (f : Fire ctx.ex i R[7] σ) (a : Started ctx "TPM_Init" (P σ "PS"))
    (b : Started ctx "Host_Init" (P σ "AS")) (c : Started ctx "Issuer_Init" (X σ "I")) :
    Bound ctx (P σ "PS") (P σ "AS") :=
  ⟨a,b,_,c,tick i,event (ctx := ctx) (i := i) "Bind" (R[7].actions[0].inst E σ).args
    ((f.firingAt ctx.valid).action _ (.head _))⟩

def tailAt : Nat → M → M
  | 0, m => m
  | i+1, m => atArg 1 (tailAt i m)
abbrev item (i : Nat) (m : M) := atArg 0 (tailAt i m)

def Registered (H : History) (p h k f : M) : Prop :=
  ∃ i σ, Fire H.ex i R[11] σ ∧ p = P σ "PS" ∧ h = P σ "AS" ∧
    k = ek (F σ "TPM_EK_Seed") ∧ f = F σ "f"

/-- A signing reply carries the platform registration corresponding to its scalar. -/
abbrev Channel (H : History) (a b m : M) :=
  tailAt 2 m = lit "ret_TPM2_Sign_2" →
    ∃ k, Device H.ex a k ∧ Registered H a b k (scalarF (item 1 m))

abbrev Verified (H : History) (s : M) :=
  ∃ i σ, Fire H.ex i R[40] σ ∧ s = view ((R[40].actions[5].inst E σ).args.getD 1 (Q (lit "missing")))

def state (H : History) (name : String) (xs : List M) : Prop :=
  let v := fun i => xs.getD i (lit "missing")
  match name with
  | "Issuer_Initialised" => Started H "Issuer_Init" (v 0)
  | "TPM_Initialised" => Started H "TPM_Init" (v 0)
  | "Host_Initialised" => Started H "Host_Init" (v 0)
  | "F_Paired" => Linked H (v 0) (v 1)
  | "TPM_DAA_SK" => ∃ h, Registered H (v 0) h (v 1) (v 2) ∧ Linked H (v 0) h
  | "Out_S" => Channel H (v 0) (v 1) (v 2)
  | "Sec" | "In_S" => Channel H (v 0) (v 1) (v 2) ∧ Linked H (v 0) (v 1)
  | "Host_Join_Complete" | "Host_BaseName" | "Host_State_07" | "Host_State_08" | "Host_State_09" =>
      Device H.ex (v 0) (v 2)
  | "SignatureVerified" => Verified H (v 1)
  | _ => True

abbrev HoldsAt (H : History) (p : GFact FV PV E) := state H p.name (p.args.map view)
abbrev Preserves (H : History) (r : Rule) :=
  ∀ {i σ}, Fire H.ex i r σ → (∀ p ∈ r.premises, HoldsAt H (p.inst E σ)) →
    ∀ q ∈ r.conclusions ++ r.actions, HoldsAt H (q.inst E σ)

local macro "unrelatedMessage" : tactic => `(tactic|
  intro eq <;> first | exact (of_decide_eq_false (by decide +kernel)) eq | (cases eq <;> done))

theorem platform (ctx : History) {r : Rule}
    (hr : r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  all_goals try (exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩)
  all_goals try (have a := pre _ (.head _); exact ⟨a.1,a.2⟩)
  all_goals try (exact ⟨Msg.Built.pub _,rfl,tick i,(f.firingAt ctx.valid).action _ (.head _)⟩)
  all_goals try (exact started (ctx := ctx) f "PS" "TPM_Init" ((f.firingAt ctx.valid).action _ (.head _)))
  all_goals try (exact started (ctx := ctx) f "AS" "Host_Init" ((f.firingAt ctx.valid).action _ (.head _)))
  all_goals try unrelatedMessage
  · exact .inr (bound (ctx := ctx) f (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))))
  · exact .inl (bound (ctx := ctx) f (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))))
  · exact ⟨_,⟨i,σ,f,rfl,rfl,rfl,rfl⟩,Or.symm (pre _ (.head _)).2⟩

private theorem enrolled27 (σ : GS) (ex : Exe) : HasPlatform ex (R[27].premises[2].inst E σ) =
    Enrolled ex (P σ "PS") (ek (F σ "TPM_EK_Seed")) (F σ "f") := by rfl

private theorem enrolled38 (σ : GS) (ex : Exe) : HasPlatform ex (R[38].premises[1].inst E σ) =
    Enrolled ex (P σ "PS") (ek (F σ "TPM_EK_Seed")) (F σ "f") := by rfl

theorem enrolment (ctx : History) {r : Rule}
    (hr : r ∈ [R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  all_goals try unrelatedMessage
  · have enrolled : Enrolled ctx.ex (P σ "PS") (ek (F σ "TPM_EK_Seed")) (F σ "f") :=
      enrolled27 σ ctx.ex ▸ platformPremises ctx f R[27].premises[2] (.tail _ (.tail _ (.head _)))
    exact enrolled.1

theorem prepare (ctx : History) {r : Rule}
    (hr : r ∈ [R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38], R[39], R[40]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  all_goals try unrelatedMessage
  · exact pre R[30].premises[0] (.head _)
  · exact pre R[31].premises[1] (.tail _ (.head _))
  · exact pre R[32].premises[0] (.head _)
  · exact pre R[35].premises[2] (.tail _ (.tail _ (.head _)))
  · intro _
    have a := pre _ (.head _)
    obtain ⟨host,reg,link⟩ := pre _ (.tail _ (.head _))
    have hostEq : P σ "AS" = host := partner (Or.symm a.2) link
    have enrolled : Enrolled ctx.ex (P σ "PS") (ek (F σ "TPM_EK_Seed")) (F σ "f") :=
      enrolled38 σ ctx.ex ▸ platformPremises ctx f R[38].premises[1] (.tail _ (.head _))
    refine ⟨ek (F σ "TPM_EK_Seed"),enrolled.1,?_⟩
    change Registered ctx (P σ "PS") (P σ "AS") (ek (F σ "TPM_EK_Seed")) (F σ "f")
    rw [hostEq]
    exact reg
  · exact ⟨i,σ,f,rfl⟩

private def tracked (name : String) : Bool :=
  ["Issuer_Initialised","TPM_Initialised","Host_Initialised","F_Paired","TPM_DAA_SK",
   "Out_S","Sec","In_S","Host_Join_Complete","Host_BaseName","Host_State_07","Host_State_08","Host_State_09","SignatureVerified"].contains name

private theorem skipped (ctx : History) {p : GFact FV PV E} (hp : tracked p.name = false) : HoldsAt ctx p := by
  unfold HoldsAt state
  split <;> first | trivial | (rename_i eq; simp [tracked,eq] at hp)

theorem preserves (ctx : History) {r : Rule} (hr : r ∈ R ++ [freshRule]) : Preserves ctx r := by
  let setup := R.take 14
  let enrol := (R.drop 14).take 15
  let prep := (R.drop 29).take 12
  have parts : R ++ [freshRule] = ((setup ++ enrol) ++ prep) ++ (R.drop 41 ++ [freshRule]) := by rfl
  rw [parts] at hr
  simp only [List.mem_append] at hr
  rcases hr with ((h | h) | h) | (h | h)
  · intro i σ f; exact platform ctx h f
  · intro i σ f; exact enrolment ctx h f
  · intro i σ f; exact prepare ctx h f
  all_goals
    intro i σ f pre q mem
    apply skipped
    change tracked q.name = false
  · have rest : (R.drop 41).all (fun t => (t.conclusions ++ t.actions).all fun c => !tracked c.name) = true := by decide +kernel
    simpa using List.all_eq_true.mp (List.all_eq_true.mp rest r h) q mem
  · obtain rfl := List.mem_singleton.mp h
    change q ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    rfl

theorem premise (H : History) {i σ r} (f : Fire H.ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    HoldsAt H (p.inst E σ) :=
  Execution.Fired.premise_invariant (T := deep) H.valid (HoldsAt H)
    (fun fire hr => preserves H hr fire) f _ mem

theorem signedKey (H : History) {i σ} (f : Fire H.ex i R[39] σ) :
    Registered H (P σ "PS") (P σ "AS") (ek (F σ "TPM_EK_Seed")) (X σ "f") := by
  have channel := premise H f R[39].premises[0] (.head _)
  have host := premise H f R[39].premises[2] (.tail _ (.tail _ (.head _)))
  obtain ⟨k,device,registered⟩ := channel.1 rfl
  have same : ek (F σ "TPM_EK_Seed") = k := oneEndorsement (H := H) host device
  rw [same]
  exact registered

end TPM_DAA_JoinSign_withFix_BSN.SignFrame

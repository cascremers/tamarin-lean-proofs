import Distribution.examples.idbased.Shared.IBSSimplifiedAlivenessInvariant

namespace SimplifiedIBS
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

private theorem appInst (f : FunctionSymbolName) (xs : List TheoryTerm) (σ : GS) :
    (Term.app f xs).inst σ = .app f (xs.map (Term.inst σ)) := by
  apply congrArg (Term.app f)
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (x.inst σ)) ih

private theorem applied {p} (h : History p) (f : FunSym) : Preserves h (appKRule f) := by
  intro i σ _ pre
  let xs : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  change h.clean ((Term.app f.name xs).inst σ) ∧ True
  rw [appInst]
  refine ⟨appSafe _ _ _ _ ?_,trivial⟩
  rintro _ mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  apply (all_iff _).1 pre ((⟨"K",true,[x]⟩ : Fact TheoryTerm).inst (E p) σ)
  exact List.mem_map_of_mem (List.mem_map_of_mem (f := fun t => (⟨"K",true,[t]⟩ : Fact TheoryTerm)) hx)

private theorem preserved {p} (h : History p) (r : Rule) (hr : r ∈ (T p).protocolAndDeductionRules ++ [freshRule]) :
    Preserves h r := by
  rcases List.mem_append.mp hr with ordinary | fresh
  · rcases List.mem_append.mp ordinary with prot | ded
    · exact protocol h r prot
    have form : messageDeductionRules (T p).sig = [outRule,inRule,freshKRule,pubKRule] ++ (T p).sig.funs.map appKRule := by
      cases p <;> rfl
    rw [form] at ded
    rcases List.mem_append.mp ded with basic | app
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at basic
      rcases basic with rfl|rfl|rfl|rfl
      · exact fun _ _ _ pre => ⟨pre.1,trivial⟩
      · exact fun _ _ _ pre => ⟨pre.1,pre.1,trivial⟩
      · exact freshKnowledge h
      · intro _ σ fire _
        obtain ⟨n,value⟩ := fire.sorted ⟨"x",.pub⟩
        change P σ "x" = .pub n at value
        exact ⟨show h.clean (P σ "x") from value ▸ publicSafe n,trivial⟩
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
      exact applied h f
  · obtain rfl := List.mem_singleton.mp fresh
    exact fun _ _ _ _ => ⟨trivial,trivial⟩

private theorem History.premise {p i r σ} (h : History p) (fire : Fire h.ex i r σ)
    (f : Fact TheoryTerm) (mem : f ∈ r.premises) : h.state (f.inst (E p) σ) := by
  apply fire.premise_invariant h.valid h.state _ f mem
  intro j rr τ fired incl prev q output
  have inherited : All h.state (rr.inst (E p) τ).premises := (all_iff _).2 (by
    rintro z hz
    change z ∈ rr.premises.map (Fact.inst (E p) τ) at hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact prev x hx)
  apply (all_iff _).1 (preserved h rr incl j τ fired inherited)
  exact List.mem_append.mpr ((List.mem_append.mp output).imp
    (fun hx => List.mem_map_of_mem hx) (fun hx => List.mem_map_of_mem hx))

private abbrev premise (p : Bool) (n : Nat) := (R p 7).premises.getD n ⟨"",false,[]⟩
private abbrev checkEvent (p : Bool) := (R p 7).actions.getD 1 ⟨"",false,[]⟩
private abbrev guardArg (p : Bool) (n : Nat) := (checkEvent p).args.getD n (.pub "")
private abbrev body (left right : String) (key : M) := tuple (lit left) (tuple (lit right) key)
private abbrev claim (σ : GS) := tuple (lit "Responder") (tuple (V σ "ini_share") (tuple (V σ "resp_share") (V σ "Ini")))

private theorem accepted {p i σ} (h : History p) (adm : (T p).IsAdmissibleTrace h.ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts (T p).sig) (fire : Fire h.ex i (R p 7) σ) :
    cls p (V σ "Resp") ≠ h.who := by
  intro matchId
  have state := h.premise fire (premise p 0) (by cases p <;> exact .head _)
  have input := h.premise fire (premise p 1) (by cases p <;> exact .tail _ (.head _))
  have good : h.clean (tuple (V σ "Resp") (tuple (V σ "resp_share") (V σ "signature"))) := by cases p <;> exact input
  have sig := (pairParts _ _ (pairParts _ _ good).2).2
  have seed : ((h.obs (cls p (V σ "Master_Sign_pk"))) []).point 9 = true := by cases p <;> exact state
  have declared (n : Nat) (hn : n < 2) : ((guardArg p n).inst σ).Built (T p).sig := by
    apply (T p).built_term (by cases p <;> intro k <;> contradiction) fire.sorted
    match n,hn with
    | 0,_ | 1,_ => cases p <;> decide +kernel
  have ev := (fire.firingAt h.valid).action (checkEvent p) (by cases p <;> exact .tail _ (.head _))
  have equal : cls p ((guardArg p 0).inst σ) = cls p ((guardArg p 1).inst σ) := by
    apply Msg.cls_eq_iff.mpr
    cases p <;> exact adm.2 _ (.head _) θ sorts _ (declared 0 (by decide)) _ (declared 1 (by decide)) _ ev
  apply verificationImpossible h.who h.selected (V σ "Master_Sign_pk") (V σ "Resp") (claim σ) (V σ "signature")
    sig matchId seed
  cases p <;> exact equal

private abbrev termVar (name : String) (s : MSort := .msg) : TheoryTerm := .var ⟨name,s⟩
private def keyExpr (p : Bool) : TheoryTerm :=
  let point := Term.app "pmult" [termVar "b" .fresh,termVar "Master_Auth_pk"]
  let share := termVar "ini_share"
  .app "KDF" [.app "em" (if p then [share,point] else [point,share])]

abbrev Running {p} (ex : Execution FV PV (E p)) (b : C p) :=
  ∃ x : M, x.Built (T p).sig ∧ ∃ k : M, k.Built (T p).sig ∧ ∃ t,
    ex.trace.actionOccursAt (row "Running" [b,cls p x,cls p (body "Responder" "Initiator" k)]) t

theorem peerAlive {p ex} (valid : Valid (p := p) ex) (adm : (T p).IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts (T p).sig) {a b k : M} {t : Rat}
    (commit : ex.trace.actionOccursAt (row "Commit" [cls p a,cls p b,cls p (body "Initiator" "Responder" k)]) t)
    (noUser : ∀ t, ¬ ex.trace.actionOccursAt (row "Reveal" [cls p (lit "ID_SIGN"),cls p b]) t)
    (noMaster : ∀ t, ¬ ex.trace.actionOccursAt (row "Reveal" [cls p (lit "PKG"),cls p (lit "SIGN")]) t) :
    Running ex (cls p b) := by
  apply Classical.byContradiction
  intro absent
  let h : History p := ⟨ex,valid,cls p b,noUser,noMaster,by
    intro i σ fire same
    apply absent
    have keyBuilt := (T p).built_term (by cases p <;> intro n <;> contradiction) fire.sorted (keyExpr p) (by cases p <;> decide +kernel)
    refine ⟨V σ "Ini",fire.sorted ⟨"Ini",.msg⟩,(keyExpr p).inst σ,keyBuilt,((i+1 : Nat) : Rat),?_⟩
    have act := (fire.firingAt valid).action ((R p 6).actions.getD 6 ⟨"",false,[]⟩) (by cases p <;> exact List.getElem_mem (l := (R _ 6).actions) (n := 6) (by decide))
    rw [← same]
    cases p <;> exact act⟩
  obtain ⟨ep,mem,σ,i,fire,_,fields⟩ := Execution.fired_of_action (T := T p) valid commit
  have source : (T p).emitters "Commit" = [(R p 7,(R p 7).actions.getD 6 ⟨"",false,[]⟩)] := by cases p <;> rfl
  rw [show (row "Commit" [cls p a,cls p b,cls p (body "Initiator" "Responder" k)]).name = "Commit" from rfl,source] at mem
  obtain rfl := List.mem_singleton.mp mem
  have peer := congrArg (fun f : GFact FV PV (E p) => f.args[1]?) fields
  have same : cls p (V σ "Resp") = cls p b := by cases p <;> exact Option.some.inj peer
  exact accepted h adm θ sorts fire same

end
end SimplifiedIBS

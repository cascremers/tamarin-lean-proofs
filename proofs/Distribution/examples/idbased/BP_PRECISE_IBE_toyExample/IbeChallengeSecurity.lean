import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.IbeChallengeInvariant
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace PreciseIBE
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem appInst (f : FunctionSymbolName) (xs : List TheoryTerm) (σ : GS) :
    (Term.app f xs).inst σ = .app f (xs.map (Term.inst σ)) := by
  apply congrArg (Term.app f)
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (x.inst σ)) ih

private theorem applied (h : History) (f : FunSym) : Preserves h (appKRule f) := by
  intro i σ _ pre
  let xs : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  change Visible h (Q ((Term.app f.name xs).inst σ)) ∧ True
  rw [appInst]
  refine ⟨visibleApp _ _ ?_,trivial⟩
  rintro _ mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  apply (all_iff _).1 pre ((⟨"K",true,[x]⟩ : Fact TheoryTerm).inst E σ)
  exact List.mem_map_of_mem (List.mem_map_of_mem (f := fun t => (⟨"K",true,[t]⟩ : Fact TheoryTerm)) hx)

private theorem preserved (h : History) (r : Rule) (hr : r ∈ theory.protocolAndDeductionRules ++ [freshRule]) :
    Preserves h r := by
  rcases List.mem_append.mp hr with ordinary | fresh
  · rcases List.mem_append.mp ordinary with prot | ded
    · exact protocol h r prot
    have form : messageDeductionRules theory.sig = [outRule,inRule,freshKRule,pubKRule] ++ theory.sig.funs.map appKRule := rfl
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
        exact ⟨show Visible h (Q (P σ "x")) from value ▸ publicValue h n,trivial⟩
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
      exact applied h f
  · obtain rfl := List.mem_singleton.mp fresh
    exact fun _ _ _ _ => ⟨trivial,trivial⟩

private theorem step (h : History) {i r σ} (fired : Fire h.ex i r σ)
    (incl : r ∈ theory.protocolAndDeductionRules ++ [freshRule])
    (prev : ∀ p ∈ r.premises, h.state (p.inst E σ)) (q : Fact TheoryTerm) (output : q ∈ r.conclusions ++ r.actions) :
    h.state (q.inst E σ) := by
  have inherited : All h.state (r.inst E σ).premises := (all_iff _).2 (by
    rintro z hz
    change z ∈ r.premises.map (Fact.inst E σ) at hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact prev x hx)
  apply (all_iff _).1 (preserved h r incl i σ fired inherited)
  exact List.mem_append.mpr ((List.mem_append.mp output).imp
    (fun hx => List.mem_map_of_mem hx) (fun hx => List.mem_map_of_mem hx))

theorem History.secret (h : History) {q t u} (sent : h.ex.trace.actionOccursAt (row "Secret" [q]) t)
    (known : h.ex.trace.actionOccursAt (row "K" [q]) u) : False := by
  have a : h.masks.bits q = ones := Execution.valid_action_invariant h.valid h.state (step h) sent
  have b : Visible h q := Execution.valid_action_invariant h.valid h.state (step h) known
  have bad : true = false := congrFun (a.symm.trans b.2) []
  contradiction

abbrev transcript (who peer : String) (x : M) := tuple (lit who) (tuple (lit peer) x)
abbrev Running (ex : Run) (b a : C) := ∃ x : M, x.Built theory.sig ∧ ∃ t,
    ex.trace.actionOccursAt (row "Running" [b,a,Q (transcript "Responder" "Initiator" x)]) t
private abbrev action (r k : Nat) := (R r).actions.getD k ⟨"",false,[]⟩
private abbrev guardArg (n : Nat) := (action 6 0).args.getD n (.pub "")

private theorem impossible {i σ} (h : History) (off : h.both = false) (fire : Fire h.ex i (R 6) σ)
    (adm : theory.IsAdmissibleTrace h.ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts theory.sig) : False := by
  have old : h.masks.bits (Q (F σ "challenge")) = ones := fire.premise_invariant h.valid h.state (step h)
    ((R 6).premises.getD 0 ⟨"",false,[]⟩) (.head _)
  have wire : Visible h (Q (tuple (V σ "U") (V σ "V"))) := fire.premise_invariant h.valid h.state (step h)
    ((R 6).premises.getD 1 ⟨"",false,[]⟩) (.tail _ (.head _))
  have clear := (visibleParts wire).2.2
  have declared (n : Nat) (hn : n < 2) : ((guardArg n).inst σ).Built theory.sig := by
    apply theory.built_term (by intro k <;> contradiction) fire.sorted
    match n,hn with
    | 0,_ | 1,_ => decide +kernel
  have ev := (fire.firingAt h.valid).action (action 6 0) (.head _)
  have equal : Q ((guardArg 0).inst σ) = Q ((guardArg 1).inst σ) := by
    apply Msg.cls_eq_iff.mpr
    exact adm.2 _ (.head _) θ sorts _ (declared 0 (by decide)) _ (declared 1 (by decide)) _ ev
  let key := em (V σ "User_sk") (V σ "U")
  have bad := congrArg (fun q => h.masks.bits q [false]) equal
  change combine (h.masks.bits (Q (V σ "V"))) (h.masks.bits (Q (h2 key))) [false] = h.masks.bits (Q (F σ "challenge")) [] at bad
  rw [clear,old,h.masks.hashBits] at bad
  change combine Exposure.clear (pad (h.incoming (Q key)) (h.both && marked Alice h.second (Q key))) [false] = true at bad
  rw [off] at bad
  cases val : h.incoming (Q key) <;> rw [val] at bad <;> exact Bool.noConfusion bad

private abbrev rawVar (s : String) : TheoryTerm := .var ⟨s,.msg⟩
private abbrev answerExpr : TheoryTerm := .app "snd" [.app "snd" [.app "xor" [rawVar "V", .app "h2" [.app "em" [rawVar "User_sk",rawVar "U"]]]]]

theorem peerAlive {ex a b x t} (valid : Valid ex) (adm : theory.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts theory.sig)
    (sent : ex.trace.actionOccursAt (row "Commit" [a,b,Q (transcript "Initiator" "Responder" x)]) t)
    (noMaster : ∀ u, ¬ ex.trace.actionOccursAt (reveal "MASTER_KEY" (Q (lit "PKG"))) u)
    (noUser : ∀ u, ¬ ex.trace.actionOccursAt (reveal "USER_KEY" b) u) : Running ex b a := by
  obtain ⟨ep,mem,σ,i,fire,_,fields⟩ := Execution.fired_of_action (T := theory) valid sent
  have source : theory.emitters "Commit" = [(R 6,action 6 1)] := rfl
  change ep ∈ theory.emitters "Commit" at mem
  rw [source] at mem
  obtain rfl := List.mem_singleton.mp mem
  have alice : Alice = a := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) fields)
  have bob : Bob = b := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) fields)
  subst a b
  apply Classical.byContradiction
  intro denied
  let h : History := ⟨ex,valid,false,noMaster,noUser,by intro eq; contradiction,by
    intro _ j τ firing
    apply denied
    exact ⟨answerExpr.inst τ,theory.built_term (by intro k; contradiction) firing.sorted answerExpr (by decide +kernel),
      ((j+1 : Nat) : Rat),(firing.firingAt valid).action (action 5 1) (.tail _ (.head _))⟩⟩
  exact impossible h rfl fire adm θ sorts

end
end PreciseIBE

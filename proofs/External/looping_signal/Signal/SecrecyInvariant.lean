import External.looping_signal.Signal.SecrecyRatchet

namespace SignalSecrecy
open Tamarin.Semantics DHObservation SealedExposure
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem appInst (f : FunctionSymbolName) (xs : List TheoryTerm) (σ : GS) :
    (Term.app f xs).inst σ = .app f (xs.map (Term.inst σ)) := by
  apply congrArg (Term.app f)
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (x.inst σ)) ih

private theorem deductApp {s} (h : History s) (f : FunSym) : Preserves h (appKRule f) := by
  intro i σ _ pre
  let xs : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  change Safe (view h.tags (cls ((Term.app f.name xs).inst σ))) ∧ True
  rw [appInst]
  refine ⟨safeApp h.tags _ _ ?_,trivial⟩
  rintro _ mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  apply (every_iff _).1 pre ((⟨"K",true,[x]⟩ : Fact TheoryTerm).inst E σ)
  exact List.mem_map_of_mem (List.mem_map_of_mem (f := fun t => (⟨"K",true,[t]⟩ : Fact TheoryTerm)) hx)

private theorem derivations {s} (h : History s) (r : Rule) (hr : r ∈ messageDeductionRules Signal.deep.sig) :
    Preserves h r := by
  change r ∈ [outRule,inRule,freshKRule,pubKRule] ++ Signal.deep.sig.funs.map appKRule at hr
  rcases List.mem_append.mp hr with basic | app
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at basic
    rcases basic with rfl | rfl | rfl | rfl
    · exact fun _ _ _ p => ⟨p.1,trivial⟩
    · exact fun _ _ _ p => ⟨p.1,p.1,trivial⟩
    · exact freshKnowledge h
    · exact publicKnowledge h
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
    exact deductApp h f

private theorem protocol {s} (h : History s) (r : Rule) (hr : r ∈ (theoryFor s).rules) : Preserves h r := by
  cases s
  · change r ∈ [keygen,Signal.deep.rules[1],sender false,sendRule,receiver false,receiveRule false,
      outerSend false,outerReceive false] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact keygenPreserves h | exact ordinaryReveal h | exact senderPreserves h |
      exact sendPreserves h | exact receiverPreserves h | exact receivePreserves h |
      exact outerSenderPreserves h | exact outerReceiverPreserves h
  · change r ∈ [keygen,SignalRevealing.deep.rules[1],SignalRevealing.deep.rules[2],SignalRevealing.deep.rules[3],
      sender true,sendRule,receiver true,receiveRule true,outerSend true,outerReceive true] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact keygenPreserves h | exact separateLtk h | exact separatePrekey h |
      exact separateEphemeral h | exact senderPreserves h | exact sendPreserves h | exact receiverPreserves h |
      exact receivePreserves h | exact outerSenderPreserves h | exact outerReceiverPreserves h

private theorem step {s} (h : History s) {r : Rule} (hr : r ∈ (theoryFor s).protocolAndDeductionRules ++ [freshRule]) :
    Preserves h r := by
  rcases List.mem_append.mp hr with rule | fresh
  · rcases List.mem_append.mp rule with model | intruder
    · exact protocol h r model
    · exact derivations h r intruder
  · obtain rfl := List.mem_singleton.mp fresh
    exact fun _ _ _ _ => ⟨trivial,trivial⟩

private theorem History.action {s} (h : History s) {t f} (occurs : h.ex.trace.actionOccursAt f t) : h.inv f := by
  apply Execution.valid_action_invariant (T := theoryFor s) h.valid h.inv _ occurs
  intro i r σ fire member pre p output
  have inherited : Every h.inv (r.inst E σ).premises := (every_iff _).2 (by
    rintro _ mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact pre x hx)
  apply (every_iff _).1 (step h member i σ fire inherited)
  exact List.mem_append.mpr ((List.mem_append.mp output).imp
    (fun hx => List.mem_map_of_mem hx) (fun hx => List.mem_map_of_mem hx))

/-- The selected send marks its fresh plaintext. Every network observation
remains clear under the same interpretation throughout the execution. -/
theorem History.secret {s} (h : History s) {t u m}
    (sent : h.ex.trace.actionOccursAt (row "Send" [m,h.a,h.b]) t) :
    ¬ h.ex.trace.actionOccursAt (row "K" [m]) u := by
  intro known
  have marked := h.action sent rfl rfl
  have clear := (h.action known).2
  change visible (view h.tags m).2 [] = true at marked
  change visible (view h.tags m).2 = Exposure.clear at clear
  rw [clear] at marked
  contradiction

end SignalSecrecy

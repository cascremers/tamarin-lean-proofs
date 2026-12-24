/-
  Design document §16, step 4 (D51 batch): the lemma `message_authentication` of
  `manual/code/ChannelExample_auth.spthy` (an authentic channel: the message is also sent in
  clear), proven with Bob DyLean's methodology. What travels on the channel from `A` is a
  publishable value that `A` sent. (The two secrecy lemmas are false; the replay refutes them.)
-/
import Distribution.manual.code.ChannelExample_auth.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin

namespace ChannelExample_auth

#tamarin_proof_traces

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-- What travels on the authentic channel from `A`: a publishable value that `A` sent. -/
def chan (A x : Bytes) (tr : ProofTrace) : Prop :=
  x.Publishable tr ∧ ∃ i, ActionAt tr.erase i (LAction.user (Action.Send A x))

theorem chan_later {A x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chan A x tr1) : chan A x tr2 := by
  obtain ⟨hp, i, ha⟩ := h
  exact ⟨Bytes.Publishable.mono_fast x tr1 tr2 hle hp, i, actionAt_later (Trace.erase.mono tr1 tr2 hle) ha⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_A A _ x => chan A x tr
    | .Auth A x => chan A x tr
    | .In_A A _ x => chan A x tr
  inv_later := by intro f tr1 tr2 hle h; cases f <;> exact chan_later hle h

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Authentic I n => ∃ j, ActionAt tr.erase j (LAction.user (Action.Send I n))
    | _ => True

#tamarin_proof_invariant

theorem chanOut_ok : RuleInv ChanOut_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨hA, hB, -⟩ := hwf
  have h := hprems (Prem.linear (LFact.user (Fact.Out_A σ.A σ.B σ.x))) (by simp [ChanOut_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_A, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ChanOut_A, List.mem_singleton] at hc
    subst hc
    exact chan_later hle h
  · intro o ho
    simp only [ChanOut_A, List.mem_singleton] at ho
    subst ho
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hA tr', isPub_publishable hB tr', (chan_later hle h).1⟩⟩

theorem chanIn_ok : RuleInv ChanIn_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Auth σ.A σ.x))) (by simp [ChanIn_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_A, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_A]⟩⟩
  intro c hc
  simp only [ChanIn_A, List.mem_singleton] at hc
  subst hc
  exact chan_later hle h⟩

theorem i1_ok : RuleInv I_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, I_1, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨?_, by simp [I_1]⟩
  intro c hc
  simp only [I_1, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  obtain ⟨i, hia⟩ := actionAt_of_logged hlog (a := Action.Send σ.I fr[0]) (List.mem_cons_self ..)
  have hl' : fr[0].label tr' = Label.pub := hl
  exact ⟨⟨hi, (congrArg (fun L => L.CanFlow Label.pub tr'.erase) hl').mpr (Label.canFlow_refl _ _)⟩, i, hia⟩⟩

theorem r1_ok : RuleInv R_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_A σ.I σ.R σ.n))) (by simp [R_1])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨-, i, hia⟩ := h
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [R_1], by simp [R_1]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [R_1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact ⟨i, hia⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · exact ⟨_, chanOut_ok⟩
  · exact ⟨_, chanIn_ok⟩
  · exact ⟨_, i1_ok⟩
  · exact ⟨_, r1_ok⟩

/-- **`message_authentication`**, proven with Bob DyLean's methodology. -/
theorem message_authentication_proof : message_authentication := by
  intro tr h _ _ I n j hj
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hj
  obtain ⟨i, hi⟩ := Trace.eventInv_of_eventLoggedAt ri j trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hi
  obtain ⟨hlt, hi'⟩ := actionAt_prefix hi
  exact ⟨i, hi', hlt⟩

end ChannelExample_auth

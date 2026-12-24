/-
  Design document §16, step 4 (D51 batch): the lemmas of `manual/code/ChannelExample_sec.spthy`
  (a secure channel, modelled by persistent facts), proven with Bob DyLean's methodology:
  `nonce_secret_initiator`, `nonce_secret_receiver` and `message_authentication`. Nothing
  is revealed and nothing is sent in clear: the initiator's nonce is secret, and what travels
  on the channel from `A` is a secret that `A` sent.
-/
import Distribution.manual.code.ChannelExample_sec.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin

namespace ChannelExample_sec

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

/-- What travels on the secure channel from `A`: a secret that `A` sent. -/
def chan (A x : Bytes) (tr : ProofTrace) : Prop :=
  x.Invariant tr ∧ x.label tr = Label.secret ∧ ∃ i, ActionAt tr.erase i (LAction.user (Action.Send A x))

theorem chan_later {A x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chan A x tr1) : chan A x tr2 := by
  obtain ⟨hi, hl, i, ha⟩ := h
  exact ⟨Bytes.Invariant.mono_fast x tr1 tr2 hle hi,
    by rw [← Bytes.label.mono x tr1 tr2 hle (Bytes.wellFormed_of_invariant x tr1 hi)]; exact hl,
    i, actionAt_later (Trace.erase.mono tr1 tr2 hle) ha⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_S A _ x => chan A x tr
    | .Sec A _ x => chan A x tr
    | .In_S A _ x => chan A x tr
  inv_later := by intro f tr1 tr2 hle h; cases f <;> exact chan_later hle h

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret_I n => n.Invariant tr ∧ n.label tr = Label.secret
    | .Secret_R n => n.Invariant tr ∧ n.label tr = Label.secret
    | .Authentic I n => ∃ j, ActionAt tr.erase j (LAction.user (Action.Send I n))
    | _ => True

#tamarin_proof_invariant

theorem chanOut_ok : RuleInv ChanOut_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_S σ.A σ.B σ.x))) (by simp [ChanOut_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanOut_S]⟩⟩
  intro c hc
  simp only [ChanOut_S, List.mem_singleton] at hc
  subst hc
  exact chan_later hle h⟩

theorem chanIn_ok : RuleInv ChanIn_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sec σ.A σ.B σ.x))) (by simp [ChanIn_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_S]⟩⟩
  intro c hc
  simp only [ChanIn_S, List.mem_singleton] at hc
  subst hc
  exact chan_later hle h⟩

theorem i1_ok : RuleInv I_1 (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  have hn := hfr 0 (by decide)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact ⟨hn.1, hn.2.1⟩
  intro tr' hle _ hlog
  refine ⟨?_, by simp [I_1]⟩
  intro c hc
  simp only [I_1, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle hn
  obtain ⟨i, hia⟩ := actionAt_of_logged hlog (a := Action.Send σ.I fr[0]) (List.mem_cons_self ..)
  exact ⟨hi, hl, i, hia⟩⟩

theorem r1_ok : RuleInv R_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_S σ.I σ.R σ.n))) (by simp [R_1])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hi, hl, i, hia⟩ := h
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [R_1], by simp [R_1]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [R_1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨hi, hl⟩
  · exact ⟨i, hia⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · exact ⟨_, chanOut_ok⟩
  · exact ⟨_, chanIn_ok⟩
  · exact ⟨_, i1_ok⟩
  · exact ⟨_, r1_ok⟩

/-- **`nonce_secret_initiator`**, proven with Bob DyLean's methodology. -/
theorem nonce_secret_initiator_proof : nonce_secret_initiator := by
  intro tr h _ _ n i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨hni, hnl⟩ : _ ∧ _ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  exact not_K_of_secret hinv hni hnl hj

/-- **`nonce_secret_receiver`**, proven with Bob DyLean's methodology. -/
theorem nonce_secret_receiver_proof : nonce_secret_receiver := by
  intro tr h _ _ n i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨hni, hnl⟩ : _ ∧ _ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  exact not_K_of_secret hinv hni hnl hj

/-- **`message_authentication`**, proven with Bob DyLean's methodology. -/
theorem message_authentication_proof : message_authentication := by
  intro tr h _ _ I n j hj
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hj
  obtain ⟨i, hi⟩ := Trace.eventInv_of_eventLoggedAt ri j trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hi
  obtain ⟨hlt, hi'⟩ := actionAt_prefix hi
  exact ⟨i, hi', hlt⟩

end ChannelExample_sec

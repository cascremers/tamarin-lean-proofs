/-
  Design document §16 (D70): the lemma `secret_A` of `manual/code/secrecy-asymm-large.spthy`,
  proven with Bob DyLean's methodology, without hypotheses.

  As in `secrecy-asymm` (`SecrecyAsymmDyLeanProofs.lean`), `A` sends a fresh `na` encrypted under
  `B`'s public key, and the invariant of `Secret(n)` in role `'A'` names the parties `A` and `B`
  whose keys protect `n`. Here the initiator's state `St_A_1` carries `A` (public: a registered
  agent) and `B`'s public key from `Init_A`, so the state's invariant records both.
-/
import Distribution.manual.code.secrecy_asymm_large.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin

namespace secrecy_template

#tamarin_proof_traces

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-- The label of `X`'s long-term keys: corrupt once `Reveal(X)` is logged. -/
def ltkLabel (X : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal X))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk X l => isPub X = true ∧ (l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage Usage.nothing tr)
    | .Pk X p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage Usage.nothing tr
    | .St_A_1 A _ _ pkB B => isPub A = true ∧
        ∃ l, pkB = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel B ∧ l.HasUsage Usage.nothing tr
    | .St_B_1 .. => True
    | .St_A_2 .. => True
    | .St_B_2 .. => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk X l => exact ⟨h.1, lift3 hle h.2⟩
    | Pk X p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | St_A_1 A id ltkA pkB B => obtain ⟨hA, l, rfl, h⟩ := h; exact ⟨hA, l, rfl, lift3 hle h⟩
    | St_B_1 => trivial
    | St_A_2 => trivial
    | St_B_2 => trivial

/-- `Secret(n)` in role `'A'`: its `Honest` siblings name the parties `A` and `B` whose
    keys protect `n`. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Secret n => LAction.user (Action.Role (pub "A")) ∈ acts → ∃ A B,
        LAction.user (Action.Honest A) ∈ acts ∧ LAction.user (Action.Honest B) ∈ acts ∧
        n.Invariant tr ∧ n.label tr = (ltkLabel A).join (ltkLabel B)
    | _ => True

#tamarin_proof_invariant

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hwf, h0⟩
    · exact ⟨fr[0], app_free sig_known rfl (by decide), h0⟩
  · intro m hm
    simp only [Register_pk, List.mem_singleton] at hm
    subst hm
    rw [app_free sig_known rfl (by decide)]
    exact pk_publishable h0.1⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨-, hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Reveal σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem initA_ok : RuleInv Init_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Init_A, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [Init_A])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.B σ.pkB))) (by simp [Init_A])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hA, -⟩ := h1
  obtain ⟨l, hpk, hl⟩ := h2
  refine ⟨?_, by simp [Init_A]⟩
  intro c hc
  simp only [Init_A, List.mem_singleton] at hc
  subst hc
  exact ⟨hA, l, hpk, lift3 hle hl⟩⟩

theorem initB_ok : RuleInv Init_B (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, Init_B, ActInv.inv], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [Init_B]⟩
  intro c hc
  simp only [Init_B, List.mem_singleton] at hc
  subst hc
  trivial⟩

theorem send_ok : RuleInv A_1_send (fun σ _ => (fun _ => (ltkLabel σ.A).join (ltkLabel σ.B), Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have hn := hfr 0 (by decide)
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_A_1 σ.A σ.id σ.ltkA σ.pkB σ.B))) (by simp [A_1_send])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hA, lB, hpk, hlB⟩ := h1
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_1_send, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    intro _
    exact ⟨σ.A, σ.B, by simp [A_1_send], by simp [A_1_send], hn.1, hn.2.1⟩
  intro tr' hle _ _
  obtain ⟨hlBi, hlBl, -⟩ := lift3 hle hlB
  obtain ⟨hni, hnl, -⟩ := lift3 hle hn
  refine ⟨fun c hc => by simp only [A_1_send, List.mem_singleton] at hc; subst hc; trivial, ?_⟩
  intro o ho
  simp only [A_1_send, List.mem_singleton] at ho
  subst ho
  rw [app_free sig_known rfl (by decide), pair_node sig_known rfl, hpk]
  have hAp := isPub_publishable hA tr'
  have hmi : (node "pair" [σ.A, fr[0]]).Invariant tr' := (node_Invariant _ _ _).2 ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hAp.1, hni⟩, trivial⟩
  refine aenc_publishable hmi hlBi (Bytes.wellFormed_of_invariant _ _ hlBi) (.inl ⟨?_, trivial⟩)
  rw [node_label, labelRule_pair, hlBl]
  intro trL _ hcor
  have hAc := corrupt_of_canFlow hAp.2
  simp only [Label.isCorrupt_meet, Label.isCorrupt_pub, and_true]
  refine ⟨Label.isCorrupt_mono _ _ _ (by assumption) hAc, ?_⟩
  have := (congrArg (fun L => L.IsCorrupt trL) hnl).mpr (by simp only [Label.isCorrupt_join]; exact .inr hcor)
  exact this⟩

theorem receive_ok : RuleInv B_1_receive (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨?_, fun _ _ _ _ => ⟨fun c hc => by
    simp only [B_1_receive, List.mem_singleton] at hc; subst hc; trivial, by simp [B_1_receive]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_1_receive, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  intro hrole
  simp [B_1_receive, pub_eq_pub] at hrole⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, reveal_ok⟩
  · exact ⟨_, initA_ok⟩
  · exact ⟨_, initB_ok⟩
  · exact ⟨_, send_ok⟩
  · exact ⟨_, receive_ok⟩

/-- **`secret_A`**, proven with Bob DyLean's methodology. -/
theorem secret_A_proof : secret_A := by
  intro tr h _ _ n i ⟨hs, hr⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hs
  obtain ⟨ri', hri', hrole⟩ := hr
  have he := eventLoggedAt_unique hri hri'
  subst he
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨A, B, hA, hB, hni, hnl⟩ := hev hrole
  by_cases hk : ∃ j, ActionAt trP.erase j (LAction.K n : LAction Action)
  · right
    obtain ⟨j, rj, hrj, hmj⟩ := hk
    have hkp : n.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
    have e1 := Bytes.label.mono n _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant n _ hni)
    have e2 := Bytes.label.mono n _ _ (Trace.prefix_le trP j)
      (Bytes.wellFormed_of_invariant n _ hkp.1)
    have hflow := hkp.2
    rw [e2, ← e1, hnl] at hflow
    have := hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j)) (Label.isCorrupt_pub _)
    simp only [Label.isCorrupt_join] at this
    rcases this with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨A, r, hr, ri, hri, hA⟩
    · exact ⟨B, r, hr, ri, hri, hB⟩
  · exact .inl hk

end secrecy_template

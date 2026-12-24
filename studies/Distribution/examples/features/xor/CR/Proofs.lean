/-
  Design document §16 (D70): the lemmas `alive` and `recentalive` of
  `examples/features/xor/CR.spthy`, proven with Bob DyLean's methodology, without hypotheses.

  The keys of `Setup` are secret. Every hash is a commitment whose hash predicate says that
  `h(<na, k, nb>)` comes with a `Response(na)`: the responder's hash does, and the attacker cannot
  hash the secret key. The initiator's check `Eq(h(na, k, nb), m)` is a restriction, so the action
  invariant of `Alive(na)` is conditional on it. For `recentalive`, the challenge `na` is the fresh
  value of its step (`RuleInvF`), and the responder received it, so it was generated before.
-/
import Distribution.examples.features.xor.CR.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace CR

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- `h(x)` for `x = <na, k, nb>` comes with a `Response(na)`. -/
def responded (x : Bytes) (tr : ExecTrace) : Prop :=
  ∀ na k nb, x = ⟪na, k, nb⟫ → ∃ j, ActionAt tr j (LAction.user (Action.Response na))

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := True
  hashPred x tr := responded x tr.erase

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by
    intro _ _ _ _ tr1 tr2 _ hle h na k nb hx
    obtain ⟨j, hj⟩ := h na k nb hx
    exact ⟨j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A key of `Setup`. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage Usage.nothing tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .InitLTK k => ltk k tr
    | .RespLTK k => ltk k tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact lift3 hle h

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Challenge na => (∃ p, na = freshAt p ∧ tr.length ≤ p + 1) ∧
        ∀ y, LAction.user (Action.Response y) ∉ acts
    | .Response na => na.Invariant tr
    | .Alive na => ∃ x m, LAction.user (Action.Eq x m) ∈ acts ∧
        (x = m → ∃ j, ActionAt tr.erase j (LAction.user (Action.Response na)))
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hh (x : Bytes) : h(x) = node "h" [x] := app_free sig_known rfl (by decide)

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

theorem tuple3_inj {a b c d e f : Bytes} (h : ⟪a, b, c⟫ = ⟪d, e, f⟫) :
    a = d ∧ b = e ∧ c = f := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-- What a publishable hash gives. -/
theorem hash_inv {tr : ProofTrace} {x : Bytes} (h : (node "h" [x]).Publishable tr) :
    x.Publishable tr ∨ responded x tr.erase := by
  have hi := h.1
  rw [node_Invariant, shape_hash_eq] at hi
  exact hi.2 trivial

/-! ## The rules keep the invariant -/

theorem setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.secret, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Setup]⟩⟩
    have h0 := lift3 hle (hfr 0 (by decide))
    intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact h0⟩

theorem initiator_ok : RuleInvF initiator (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [initiator, List.mem_singleton] at ha
    subst ha
    refine ⟨⟨_, (hpos 0 (by decide)).2, by simp only [initiator]; omega⟩, fun y hy => ?_⟩
    simp [initiator] at hy
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [initiator, List.mem_singleton] at hc
    subst hc
    trivial
  · intro o ho
    simp only [initiator, List.mem_singleton] at ho
    subst ho
    exact pub_label h0.1 h0.2.1⟩

theorem responder_ok : RuleInvF responder (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ hprems
    have h1 := hprems (Prem.linear (LFact.In σ.na)) (by simp [responder])
    have h2 := hprems (Prem.persistent (LFact.user (Fact.RespLTK σ.k))) (by simp [responder])
    simp only [Prem.fact, stateInv_In] at h1
    simp only [Prem.fact, stateInv_user] at h2
    have h2 : ltk σ.k tr := h2
    refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [responder], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [responder, List.mem_singleton] at ha
      subst ha
      exact h1.1
    obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    have h0 := lift3 hle (hfr 0 (by decide))
    have hnb : (fr[0]).Publishable tr' := pub_label h0.1 h0.2.1
    have hna := Bytes.Publishable.mono_fast _ _ _ hle h1
    have hk := lift3 hle h2
    intro o ho
    simp only [responder, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, hnb⟩
    rw [hh]
    refine hash_publishable ?_ trivial ?_
    · refine tuple_Invariant sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hna.1, hk.1, hnb.1⟩
    · intro na k nb hx
      obtain ⟨rfl, -, -⟩ := tuple3_inj hx
      exact ⟨j, hj _ (by simp [responder])⟩⟩

theorem initiator2_ok : RuleInvF initiator2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h2 := hprems (Prem.persistent (LFact.user (Fact.InitLTK σ.k))) (by simp [initiator2])
    have h3 := hprems (Prem.linear (LFact.In ⟪σ.m, σ.nb⟫)) (by simp [initiator2])
    simp only [Prem.fact, stateInv_user] at h2
    simp only [Prem.fact, stateInv_In] at h3
    have h2 : ltk σ.k tr := h2
    have hm := tuple_args_publishable sig_known rfl h3 (by simp) σ.m (by simp)
    refine ⟨?_, fun _ _ _ _ => ⟨by simp [initiator2], by simp [initiator2]⟩⟩
    rw [eventInv_mkInstance]
    intro a ha
    simp only [initiator2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨h(⟪σ.na, σ.k, σ.nb⟫), σ.m, by simp [initiator2], fun he => ?_⟩
      rw [← he, hh] at hm
      rcases hash_inv hm with hp | hr
      · have hk := tuple_args_publishable sig_known rfl hp (by simp) σ.k (by simp)
        have hc := corrupt_of_canFlow hk.2
        rw [h2.2.1] at hc
        exact (Label.not_isCorrupt_secret _ hc).elim
      · exact hr _ _ _ rfl
    · trivial⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, initiator_ok⟩
  · exact ⟨_, responder_ok⟩
  · exact ⟨_, initiator2_ok⟩

/-! ## The lemmas -/

/-- **`alive`**, proven with Bob DyLean's methodology: the checked hash is publishable and
    hashes the secret key, so the responder made it, with `Response(na)`. -/
theorem alive_proof : alive := by
  intro tr h _ hres x i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, y, m, hmem, hall⟩ := act_inv hinv hi
  obtain ⟨j, hj⟩ := hall (hres.1 _ _ i ⟨ri, hri, hmem⟩)
  rw [Trace.erase_prefix] at hj
  exact ⟨j, (actionAt_prefix hj).2⟩

/-- **`recentalive`**, proven with Bob DyLean's methodology: as `alive`, and the responder's
    `Response(na)` comes before `Alive(na)`, and after the challenge, whose fresh `na` it received. -/
theorem recentalive_proof : recentalive := by
  intro tr h _ hres x i k ⟨hc, ha⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, ⟨p, hx, hp⟩, hnr⟩ := act_inv hinv hc
  obtain ⟨rk, hrk, -, y, m, hmem, hall⟩ := act_inv hinv ha
  obtain ⟨j, hj⟩ := hall (hres.1 _ _ k ⟨rk, hrk, hmem⟩)
  rw [Trace.erase_prefix] at hj
  obtain ⟨hjk, hj⟩ := actionAt_prefix hj
  have hj' := hj
  obtain ⟨rj, hrj, hmj⟩ := hj'
  obtain ⟨_, _, _, hxj⟩ := act_inv hinv hj
  have hwf := Bytes.wellFormed_of_invariant _ _ hxj
  rw [hx] at hwf
  have hpj := freshAt_wellFormed hwf
  have hil := Trace.lt_length_of_eventLoggedAt _ _ _ hri
  have hjl := Trace.lt_length_of_eventLoggedAt _ _ _ hrj
  rw [Trace.length_erase] at hil hjl
  rw [Trace.length_prefix] at hpj hp
  have hij : i ≠ j := by
    rintro rfl
    obtain rfl := eventLoggedAt_unique hri hrj
    exact hnr x hmj
  refine ⟨j, hj, ?_, hjk⟩
  have : min trP.length i = i := by omega
  have : min trP.length j = j := by omega
  omega

end CR

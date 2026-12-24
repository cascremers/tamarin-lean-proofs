/-
  Design document §16, multisets (D53) and user equations: the lemmas `indivVerif_ps`,
  `indivVerif_sel` and `univVerif_sel` of
  `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_sel_ShHh.spthy` (Alethea's
  selection phase with an honest server), proven with Bob DyLean's methodology, as for
  `alethea_sel_SmHh` (`AletheaSelSmHhProofs.lean`). The honest server publishes the voters'
  pseudonyms through a multiset, `Pi(pk(h(H1, x1)) + pk(h(H2, x2)))`, which `S_1b` takes
  apart as `Pi(spkDa + spkDb)`: the arguments of a publishable union are publishable
  (`union_args_publishable`). All values are public; the server is a fourth sender on the
  authentic channel, and the agents' bulletin board `'BB'` is none of the others.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_sel_ShHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace alethea_sel_ShHh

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

/-! ## Invariants of facts and actions -/

/-- `v` is a pseudonym of `H`. -/
def pseudo (H v : Bytes) : Prop := ∃ x, v = pk(h(⟪H, x⟫))

/-- A message `m` on the authentic channel of `X`. -/
def authInv (X m : Bytes) (tr : ProofTrace) : Prop :=
  m.Publishable tr ∧
    ((∃ a b, m = ⟪pub "spkDs", a, b⟫ ∧
        ∃ j, ActionAt tr.erase j (LAction.user (Action.BB_spkDs X m))) ∨
      (∃ s, m = ⟪pub "SG", s⟫ ∧ ∃ j, ActionAt tr.erase j (LAction.user (Action.BB_SG X m))) ∨
      X = pub "E" ∨ X = pub "S")

theorem authInv_later {X m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : authInv X m tr1) :
    authInv X m tr2 := by
  have he := Trace.erase.mono tr1 tr2 hle
  obtain ⟨hp, h⟩ := h
  refine ⟨Bytes.Publishable.mono_fast _ _ _ hle hp, ?_⟩
  rcases h with ⟨a, b, hm, j, hj⟩ | ⟨s, hm, j, hj⟩ | h
  · exact .inl ⟨a, b, hm, j, actionAt_later he hj⟩
  · exact .inr (.inl ⟨s, hm, j, actionAt_later he hj⟩)
  · exact .inr (.inr h)

/-- The bulletin board `'BB'` published the candidates `a` and `b`. -/
def spkDsLogged (a b : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.BB_spkDs (pub "BB") ⟪pub "spkDs", a, b⟫))

/-- The bulletin board `'BB'` published the selection `s`. -/
def sgLogged (s : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.BB_SG (pub "BB") ⟪pub "SG", s⟫))

theorem spkDsLogged_later {a b : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : spkDsLogged a b tr1.erase) : spkDsLogged a b tr2.erase :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_S _ H v => pseudo H v
    | .Sec _ H v => pseudo H v
    | .In_S _ H v => pseudo H v
    | .Out_A X m => authInv X m tr
    | .Auth X m => authInv X m tr
    | .In_A X m => authInv X m tr
    | .Ltk _ l => l.Publishable tr
    | .Pi m => m.Publishable tr
    | .AgSt_S0 S v => S = pub "S" ∧ v.Publishable tr
    | .AgSt_S1 S v => S = pub "S" ∧ v.Publishable tr
    | .AgSt_S1b S v => S = pub "S" ∧ v.Publishable tr
    | .Env E => E = pub "E"
    | .AgSt_A0 _ v => v = ⟪pub "S", pub "BB", pub "E"⟫
    | .AgSt_H0 _ v => ∃ D, v = ⟪D, pub "BB"⟫
    | .AgSt_A1 _ v => ∃ S E a b, v = ⟪S, pub "BB", E, pub "spkDs", a, b⟫ ∧ spkDsLogged a b tr.erase
    | .AgSt_H1 H v => ∃ D dd a b, v = ⟪D, pub "BB", dd, a, b⟫ ∧ pseudo H dd
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact authInv_later hle h
      | exact Bytes.Publishable.mono_fast _ _ _ hle h
      | exact ⟨h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
      | (obtain ⟨S, E, a, b, hv, hl⟩ := h; exact ⟨S, E, a, b, hv, spkDsLogged_later hle hl⟩)
      | exact h

/-- What `H` verifies is its pseudonym and candidates that `'BB'` published; what the
    auditor verifies, candidates and a selection that `'BB'` published. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Verify_spkDD H dd a b => pseudo H dd ∧ spkDsLogged a b tr.erase
    | .Sel H dd s => pseudo H dd ∧ sgLogged s tr.erase
    | .Verify_SG _ s _ a b => spkDsLogged a b tr.erase ∧ sgLogged s tr.erase
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages -/

/-- A message from `'BB'` on the authentic channel with the tag `'spkDs'` was logged by `BB_1`. -/
theorem auth_spkDs {a b : Bytes} {tr : ProofTrace}
    (h : authInv (pub "BB") ⟪pub "spkDs", a, b⟫ tr) : spkDsLogged a b tr.erase := by
  rcases h.2 with ⟨-, -, -, j, hj⟩ | ⟨s, hs, -⟩ | he | he
  · exact ⟨j, hj⟩
  · exact absurd (tuple_head hs) (pub_ne (by decide))
  · exact absurd he (pub_ne (by decide))
  · exact absurd he (pub_ne (by decide))

/-- A message from `'BB'` on the authentic channel with the tag `'SG'` was logged by `BB_2`. -/
theorem auth_SG {s : Bytes} {tr : ProofTrace}
    (h : authInv (pub "BB") ⟪pub "SG", s⟫ tr) : sgLogged s tr.erase := by
  rcases h.2 with ⟨a, b, hs, -⟩ | ⟨-, -, j, hj⟩ | he | he
  · exact absurd (tuple_head hs) (pub_ne (by decide))
  · exact ⟨j, hj⟩
  · exact absurd he (pub_ne (by decide))
  · exact absurd he (pub_ne (by decide))

theorem pk_app_publishable {l : Bytes} {tr : ProofTrace} (h : l.Publishable tr) :
    pk(l).Publishable tr := by
  rw [app_free sig_known rfl (by decide)]; exact pk_publishable h.1

/-! ## The rules keep the invariant -/

theorem chanOutS_ok : RuleInv ChanOut_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_S σ.A σ.B σ.x))) (by simp [ChanOut_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_S, ActInv.inv], fun _ _ _ _ => ⟨?_, by simp [ChanOut_S]⟩⟩
  intro c hc
  simp only [ChanOut_S, List.mem_singleton] at hc
  subst hc
  exact h⟩

theorem chanInS_ok : RuleInv ChanIn_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sec σ.A σ.B σ.x))) (by simp [ChanIn_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_S, ActInv.inv], fun _ _ _ _ => ⟨?_, by simp [ChanIn_S]⟩⟩
  intro c hc
  simp only [ChanIn_S, List.mem_singleton] at hc
  subst hc
  exact h⟩

theorem chanOutA_ok : RuleInv ChanOut_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_A σ.A σ.x))) (by simp [ChanOut_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_A, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h' := authInv_later hle h
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [ChanOut_A, List.mem_singleton] at hc
    subst hc
    exact h'
  · intro o ho
    simp only [ChanOut_A, List.mem_singleton] at ho
    subst ho
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hwf.1 tr', h'.1⟩⟩

theorem chanInA_ok : RuleInv ChanIn_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Auth σ.A σ.x))) (by simp [ChanIn_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_A, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_A]⟩⟩
  intro c hc
  simp only [ChanIn_A, List.mem_singleton] at hc
  subst hc
  exact authInv_later hle h⟩

theorem pki_ok : RuleInv publickeyinfrastructure (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, publickeyinfrastructure, ActInv.inv], ?_⟩
  intro tr' hle _ _
  obtain ⟨h0i, h0l, -⟩ := lift3 hle (hfr 0 (by decide))
  have hp : fr[0].Publishable tr' := ⟨h0i, by rw [h0l]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [publickeyinfrastructure, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hp
    · trivial
  · intro o ho
    simp only [publickeyinfrastructure, List.mem_singleton] at ho
    subst ho
    exact pk_app_publishable hp⟩

theorem setup_ok : RuleInv Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hS := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "S") σ.skS))) (by simp [Setup])
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "D1") σ.eskD1))) (by simp [Setup])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "D2") σ.eskD2))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hS h1 h2
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Setup]⟩⟩
  have hS' := Bytes.Publishable.mono_fast _ tr tr' hle hS
  have h1' := Bytes.Publishable.mono_fast _ tr tr' hle h1
  have h2' := Bytes.Publishable.mono_fast _ tr tr' hle h2
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · refine ⟨rfl, tuple_publishable sig_known rfl (by simp) ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, hS', pub_publishable _ _, pub_publishable _ _, pk_app_publishable h1',
      pub_publishable _ _, pub_publishable _ _, pk_app_publishable h2'⟩
  · rfl
  · trivial
  · rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩⟩

theorem bb1_ok : RuleInv BB_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "spkDs", σ.spkDa, σ.spkDb⟫)))
    (by simp [BB_1])
  simp only [Prem.fact, stateInv_user] at h
  have hm := h.1
  refine ⟨by simp [eventInv_mkInstance, BB_1, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨?_, by simp [BB_1]⟩
  intro c hc
  simp only [BB_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · obtain ⟨j, hj⟩ := actionAt_of_logged hlog
      (a := Action.BB_spkDs σ.BB ⟪pub "spkDs", σ.spkDa, σ.spkDb⟫) (by simp [BB_1])
    exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hm, .inl ⟨_, _, rfl, j, hj⟩⟩⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_A0 σ.A ⟪σ.S, σ.BB, σ.E⟫))) (by simp [A_1])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB ⟪pub "spkDs", σ.spkDa, σ.spkDb⟫)))
    (by simp [A_1])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1' : ⟪σ.S, σ.BB, σ.E⟫ = ⟪pub "S", pub "BB", pub "E"⟫ := h1
  have he := tuple_inj sig_known rfl (by simp) h1'
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨-, hBB, -⟩ := he
  rw [hBB] at h2
  have hl := auth_spkDs h2
  refine ⟨by simp [eventInv_mkInstance, A_1], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [A_1]⟩
  intro c hc
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨σ.S, σ.E, σ.spkDa, σ.spkDb, by rw [hBB], spkDsLogged_later hle hl⟩
  · trivial⟩

theorem d1_ok : RuleInv D_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, D_1, ActInv.inv], fun _ _ _ _ => ⟨?_, by simp [D_1]⟩⟩
  intro c hc
  simp only [D_1, List.mem_singleton] at hc
  subst hc
  exact ⟨σ.x, rfl⟩⟩

theorem h5_ok : RuleInv H_5 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_H0 σ.H ⟪σ.D, σ.BB⟫))) (by simp [H_5])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.D σ.H σ.spkDD))) (by simp [H_5])
  have h3 := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB ⟪pub "spkDs", σ.spkDa, σ.spkDb⟫)))
    (by simp [H_5])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3
  obtain ⟨D', h1⟩ := h1
  have he := tuple_inj sig_known rfl (by simp) h1
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨-, hBB⟩ := he
  rw [hBB] at h3
  have hl := auth_spkDs h3
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [H_5, List.mem_singleton] at ha
    subst ha
    exact ⟨h2, hl⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [H_5]⟩
  intro c hc
  simp only [H_5, List.mem_singleton] at hc
  subst hc
  exact ⟨σ.D, σ.spkDD, σ.spkDa, σ.spkDb, by rw [hBB], h2⟩⟩

theorem env1_ok : RuleInv environment_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Env σ.E))) (by simp [environment_1])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, environment_1, ActInv.inv],
    fun tr' _ _ _ => ⟨?_, by simp [environment_1]⟩⟩
  intro c hc
  simp only [environment_1, List.mem_singleton] at hc
  subst hc
  exact ⟨pub_publishable _ _, .inr (.inr (.inl h))⟩⟩

theorem env2_ok : RuleInv environment_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Env σ.E))) (by simp [environment_2])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, environment_2, ActInv.inv],
    fun tr' _ _ _ => ⟨?_, by simp [environment_2]⟩⟩
  intro c hc
  simp only [environment_2, List.mem_singleton] at hc
  subst hc
  exact ⟨pub_publishable _ _, .inr (.inr (.inl h))⟩⟩

theorem bb2_ok : RuleInv BB_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "SG", σ.spkDsel⟫))) (by simp [BB_2])
  simp only [Prem.fact, stateInv_user] at h
  have hm := h.1
  refine ⟨by simp [eventInv_mkInstance, BB_2, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨?_, by simp [BB_2]⟩
  intro c hc
  simp only [BB_2, List.mem_singleton] at hc
  subst hc
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog
    (a := Action.BB_SG σ.BB ⟪pub "SG", σ.spkDsel⟫) (by simp [BB_2])
  exact ⟨Bytes.Publishable.mono_fast _ tr tr' hle hm, .inr (.inl ⟨_, rfl, j, hj⟩)⟩⟩

theorem h9_ok : RuleInv H_9 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_H1 σ.H
    ⟪σ.D, σ.BB, σ.spkDD, σ.spkDa, σ.spkDb⟫))) (by simp [H_9])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB ⟪pub "SG", σ.spkDsel⟫))) (by simp [H_9])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨D', dd, a0, b0, hv, hp⟩ := h1
  have he := tuple_inj sig_known rfl (by simp) hv
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨-, hBB, hdd, -, -⟩ := he
  rw [hBB] at h2
  have hl := auth_SG h2
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [H_9], by simp [H_9]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [H_9, List.mem_singleton] at ha
  subst ha
  exact ⟨by rw [hdd]; exact hp, hl⟩⟩

theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_A1 σ.A
    ⟪σ.S, σ.BB, σ.E, pub "spkDs", σ.spkDa, σ.spkDb⟫))) (by simp [A_2])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB ⟪pub "SG", σ.spkDsel⟫))) (by simp [A_2])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨S', E', a0, b0, hv, hl1⟩ := h1
  have he := tuple_inj sig_known rfl (by simp) hv
  simp only [List.cons.injEq, and_true, true_and] at he
  obtain ⟨-, hBB, -, ha, hb⟩ := he
  rw [hBB] at h2
  have hl2 := auth_SG h2
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [A_2], by simp [A_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha'
  simp only [A_2, List.mem_singleton] at ha'
  subst ha'
  exact ⟨by rw [ha, hb]; exact hl1, hl2⟩⟩

theorem s1a_ok : RuleInv S_1a (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S
    ⟪σ.E, σ.skS, σ.H1, σ.D1, σ.epkD1, σ.H2, σ.D2, σ.epkD2⟫))) (by simp [S_1a])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hS, hv⟩ := h
  refine ⟨by simp [eventInv_mkInstance, S_1a, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [S_1a]⟩⟩
  have hc := tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ _ _ hle hv) (by simp)
  have hx : ∀ i (hi : i < S_1a.nFresh), fr[i].Publishable tr' := fun i hi => by
    obtain ⟨h0, h1, -⟩ := lift3 hle (hfr i hi)
    exact ⟨h0, (congrArg (fun L => Label.CanFlow L Label.pub tr'.erase) h1).mpr (Label.canFlow_refl _ _)⟩
  have hx0 := hx 0 (by decide)
  have hx1 := hx 1 (by decide)
  have happ : ∀ (f : String) (xs : List Bytes), f ∈ reserved → (∀ a ∈ xs, a.Publishable tr') →
      (app sig f xs).Publishable tr' :=
    fun f xs hf h => app_publishable sig_known f xs h (.inl hf)
  have hps : ∀ (H x : Bytes), H.Publishable tr' → x.Publishable tr' →
      pk(h(⟪H, x⟫)).Publishable tr' := fun H x hH hx => by
    have ht : ⟪H, x⟫.Publishable tr' := tuple_publishable sig_known rfl (by simp) (by simp [hH, hx])
    have hh : h(⟪H, x⟫).Publishable tr' := happ _ _ (by decide) (by simp [ht])
    exact happ _ _ (by decide) (by simp [hh])
  intro c hc'
  simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl | rfl
  · refine ⟨hS, tuple_publishable sig_known rfl (by simp) (fun a ha => ?_)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hx0 | exact hx1 | exact hc _ (by simp)
  · refine ⟨happ _ _ (by decide) (fun a ha => ?_), .inr (.inr (.inr hS))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx0
    · exact hc _ (by simp)
  · refine ⟨happ _ _ (by decide) (fun a ha => ?_), .inr (.inr (.inr hS))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx1
    · exact hc _ (by simp)
  · refine happ _ _ (by decide) (fun a ha => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hps _ _ (hc σ.H1 (by simp)) hx0
    · exact hps _ _ (hc σ.H2 (by simp)) hx1⟩

theorem s1b_ok : RuleInv S_1b (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S1 σ.S
    ⟪σ.E, σ.skS, σ.H1, σ.D1, σ.epkD1, σ.H2, σ.D2, σ.epkD2, σ.x1, σ.x2⟫))) (by simp [S_1b])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Pi union(σ.spkDa, σ.spkDb)))) (by simp [S_1b])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hS, hv⟩ := h1
  have hab := union_args_publishable rfl h2
  refine ⟨by simp [eventInv_mkInstance, S_1b], fun tr' hle _ _ => ⟨?_, by simp [S_1b]⟩⟩
  have hc := tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ _ _ hle hv) (by simp)
  have ha := Bytes.Publishable.mono_fast _ _ _ hle (hab σ.spkDa (by simp))
  have hb := Bytes.Publishable.mono_fast _ _ _ hle (hab σ.spkDb (by simp))
  intro c hc'
  simp only [S_1b, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · exact ⟨tuple_publishable sig_known rfl (by simp) (by simp [pub_publishable, ha, hb]), .inr (.inr (.inr hS))⟩
  · refine ⟨hS, tuple_publishable sig_known rfl (by simp) (fun a ha' => ?_)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ha | exact hb | exact hc _ (by simp)⟩

theorem s2a_ok : RuleInv S_2a (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S1b σ.S
    ⟪σ.E, σ.skS, σ.H1, σ.D1, σ.epkD1, σ.H2, σ.D2, σ.epkD2, σ.x1, σ.x2, σ.spkDa, σ.spkDb⟫)))
    (by simp [S_2a])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hS, hv⟩ := h1
  refine ⟨by simp [eventInv_mkInstance, S_2a, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [S_2a]⟩⟩
  have hc := tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ _ _ hle hv) (by simp)
  intro c hc'
  simp only [S_2a, List.mem_singleton] at hc'
  subst hc'
  exact ⟨tuple_publishable sig_known rfl (by simp) (by simp [pub_publishable, hc σ.spkDa (by simp)]),
    .inr (.inr (.inr hS))⟩⟩

theorem s2b_ok : RuleInv S_2b (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S1b σ.S
    ⟪σ.E, σ.skS, σ.H1, σ.D1, σ.epkD1, σ.H2, σ.D2, σ.epkD2, σ.x1, σ.x2, σ.spkDa, σ.spkDb⟫)))
    (by simp [S_2b])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hS, hv⟩ := h1
  refine ⟨by simp [eventInv_mkInstance, S_2b, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [S_2b]⟩⟩
  have hc := tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ _ _ hle hv) (by simp)
  intro c hc'
  simp only [S_2b, List.mem_singleton] at hc'
  subst hc'
  exact ⟨tuple_publishable sig_known rfl (by simp) (by simp [pub_publishable, hc σ.spkDb (by simp)]),
    .inr (.inr (.inr hS))⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOutS_ok⟩
  · exact ⟨_, chanInS_ok⟩
  · exact ⟨_, chanOutA_ok⟩
  · exact ⟨_, chanInA_ok⟩
  · exact ⟨_, pki_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, s1a_ok⟩
  · exact ⟨_, s1b_ok⟩
  · exact ⟨_, bb1_ok⟩
  · exact ⟨_, a1_ok⟩
  · exact ⟨_, d1_ok⟩
  · exact ⟨_, h5_ok⟩
  · exact ⟨_, env1_ok⟩
  · exact ⟨_, env2_ok⟩
  · exact ⟨_, s2a_ok⟩
  · exact ⟨_, s2b_ok⟩
  · exact ⟨_, bb2_ok⟩
  · exact ⟨_, h9_ok⟩
  · exact ⟨_, a2_ok⟩

/-! ## The lemmas -/

/-- **`indivVerif_ps`**, proven with Bob DyLean's methodology: the voter `H` verifies its own
    pseudonym among candidates that the bulletin board published. -/
theorem indivVerif_ps_proof : indivVerif_ps := by
  intro tr h _ _
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  have key : ∀ H dd a b i, ActionAt trP.erase i (LAction.user (Action.Verify_spkDD H dd a b)) →
      pseudo H dd ∧ spkDsLogged a b trP.erase := by
    intro H dd a b i ⟨ri, hri, hmem⟩
    obtain ⟨hp, j, hj⟩ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
    rw [Trace.erase_prefix] at hj
    exact ⟨hp, j, (actionAt_prefix hj).2⟩
  refine ⟨fun H dd b i hi => ?_, fun H dd b i hi => ?_⟩
  · obtain ⟨⟨x, hx⟩, j, hj⟩ := key _ _ _ _ i hi
    exact .inl ⟨_, _, x, j, hj, hx⟩
  · obtain ⟨⟨x, hx⟩, j, hj⟩ := key _ _ _ _ i hi
    exact .inr ⟨_, _, x, j, hj, hx⟩

/-- **`indivVerif_sel`**, proven with Bob DyLean's methodology. -/
theorem indivVerif_sel_proof : indivVerif_sel := by
  intro tr h _ _ H dd i ⟨ri, hri, hmem⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨⟨x, hx⟩, j, hj⟩ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hj
  exact ⟨x, _, j, (actionAt_prefix hj).2, hx⟩

/-- **`univVerif_sel`**, proven with Bob DyLean's methodology: the auditor verifies
    candidates and a selection that the same bulletin board published. -/
theorem univVerif_sel_proof : univVerif_sel := by
  intro tr h _ _
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  have key : ∀ A s r a b i, ActionAt trP.erase i (LAction.user (Action.Verify_SG A s r a b)) →
      spkDsLogged a b trP.erase ∧ sgLogged s trP.erase := by
    intro A s r a b i ⟨ri, hri, hmem⟩
    obtain ⟨⟨j1, hj1⟩, j2, hj2⟩ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
    rw [Trace.erase_prefix] at hj1 hj2
    exact ⟨⟨j1, (actionAt_prefix hj1).2⟩, j2, (actionAt_prefix hj2).2⟩
  intro A d1 d2 a1 ha1
  obtain ⟨⟨j1, hj1⟩, j2, hj2⟩ := key _ _ _ _ _ _ ha1
  refine ⟨_, j1, j2, hj1, hj2, ?_⟩
  intro A' e1 e2 t ht
  obtain ⟨⟨k1, hk1⟩, k2, hk2⟩ := key _ _ _ _ _ _ ht
  exact ⟨_, k1, k2, hk1, hk2⟩

end alethea_sel_ShHh

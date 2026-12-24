/-
  (The thesis's copy of the CSF'20 theory, with the lemmas `TimelyP` and `AuthP` renamed `DRvoterT` and
  `DRauth`; the proofs are those of `Distribution/examples/csf20_disputeResolution/PR2_ShHh/Proofs.lean`.)
  Design document §16, dispute resolution (D55): the lemmas `DRvoterT` and `DRauth` of
  `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR2_ShHh.spthy` (protocol PR2, honest server and voter),
  proven with Bob DyLean's methodology, as for PR1 (`PR1ShHhProofs.lean`). In PR2 the voter
  sends its ballot to `P` on the undeniable channel and publishes it (`Pub(H, P, b)`), and
  `P` forwards it to `S` on the reliable channel:
  * `Pub(H, P, b)` is logged with `Send_U(H, P, b)` (then `Chan_U` makes `P` receive it) or
    with `Receive_U(H, P, b)`; `P`'s `Receive_U` is logged with `Send_R(P, S, b)`, and
    `Chan_R` makes `S_1` receive it (`Receive_R`);
  * the voter's state records that `Setup` logged `BB_P('BB', <'Ps', 'P'>)`.
  `DRvoterT` needs no hypotheses; `DRauth` needs that `S_1` runs once (`TraceDisjoint`).
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_ShHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace PR2_ShHh

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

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

/-- `S_1` received the ballot `b`. -/
def received (b : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j P S, ActionAt tr j (LAction.user (Action.Receive_R P S b))

/-- `Setup` logged that the board's `P` is `'P'`. -/
def bbP (tr : ExecTrace) : Prop :=
  ∃ m, ActionAt tr m (LAction.user (Action.BB_P (pub "BB") ⟪pub "Ps", pub "P"⟫))

theorem received_later {b : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : received b tr1) :
    received b tr2 :=
  let ⟨j, P, S, hj⟩ := h; ⟨j, P, S, actionAt_later hle hj⟩

/-- A message `m` on the authentic channel of `X`: publishable, and a ballot from `'S'` was
    received by `S_1`. -/
def authInv (X m : Bytes) (tr : ProofTrace) : Prop :=
  m.Publishable tr ∧ (X = pub "S" → ∀ b, m = ⟪pub "bs", b⟫ → received b tr.erase)

theorem authInv_later {X m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : authInv X m tr1) :
    authInv X m tr2 :=
  ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1,
    fun hX b hb => received_later (Trace.erase.mono tr1 tr2 hle) (h.2 hX b hb)⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_A X m => authInv X m tr
    | .Auth X m => authInv X m tr
    | .In_A X m => authInv X m tr
    | .Out_IR _ _ m => m.Publishable tr
    | .In_IR _ _ m => m.Publishable tr
    | .Out_IU _ _ m => m.Publishable tr
    | .In_IU _ _ m => m.Publishable tr
    | .AgSt_H0 _ v => (∃ x, v = ⟪pub "BB", pub "P", x⟫) ∧ bbP tr.erase
    | .AgSt_S0 S _ => S = pub "S"
    | .AgSt_BB0 BB v => BB = pub "BB" ∧ v = pub "S"
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact authInv_later hle h
      | exact Bytes.Publishable.mono_fast _ _ _ hle h
      | (obtain ⟨hv, m, hm⟩ := h; exact ⟨hv, m, actionAt_later (Trace.erase.mono tr1 tr2 hle) hm⟩)
      | exact h

/-- What the lemmas need of the actions, mostly about the actions logged with them. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Ballot H b => (∃ v, b = ⟪v, H⟫) ∧ LAction.user (Action.Pub H (pub "P") b) ∈ acts ∧ bbP tr.erase
    | .Receive_U _ P b => ∃ S, LAction.user (Action.Send_R P S b) ∈ acts
    | .Pub H P b => LAction.user (Action.Send_U H P b) ∈ acts ∨ LAction.user (Action.Receive_U H P b) ∈ acts
    | .Receive_R _ _ b => ∀ P S b', LAction.user (Action.Receive_R P S b') ∈ acts → b' = b
    | .End => ∃ b, LAction.user (Action.BB_recorded (pub "BB") ⟪pub "bs", b⟫) ∈ acts
    | .BB_recorded _ m => ∀ b, m = ⟪pub "bs", b⟫ → received b tr.erase
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages -/

/-! ## The rules keep the invariant -/

theorem chanOutA_ok : RuleInv ChanOut_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_A σ.A σ.x))) (by simp [ChanOut_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_A, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h' := authInv_later hle h
  refine ⟨fun c hc => by simp only [ChanOut_A, List.mem_singleton] at hc; subst hc; exact h', ?_⟩
  intro o ho
  simp only [ChanOut_A, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', h'.1])⟩

theorem chanInA_ok : RuleInv ChanIn_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Auth σ.A σ.x))) (by simp [ChanIn_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_A, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_A]⟩⟩
  intro c hc
  simp only [ChanIn_A, List.mem_singleton] at hc
  subst hc
  exact authInv_later hle h⟩

theorem chanOutIR_ok : RuleInv ChanOut_IR (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR σ.A σ.B σ.m))) (by simp [ChanOut_IR])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chanInIR_ok : RuleInv ChanIn_IR (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR]⟩⟩
  intro c hc
  simp only [ChanIn_IR, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem chanOutIU_ok : RuleInv ChanOut_IU (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IU σ.A σ.B σ.m))) (by simp [ChanOut_IU])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IU, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IU], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IU, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chanInIU_ok : RuleInv ChanIn_IU (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IU])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IU, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IU]⟩⟩
  intro c hc
  simp only [ChanIn_IU, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem fakeEvidence_ok : RuleInv fakeEvidence (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, fakeEvidence, ActInv.inv],
    fun _ _ _ _ => ⟨by simp [fakeEvidence], by simp [fakeEvidence]⟩⟩⟩

theorem pki_ok : RuleInv publickeyinfrastructure (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, publickeyinfrastructure, ActInv.inv], fun tr' hle _ _ => ?_⟩
  obtain ⟨h0i, -, -⟩ := lift3 hle (hfr 0 (by decide))
  refine ⟨by simp [publickeyinfrastructure, FactInv.inv], ?_⟩
  intro o ho
  simp only [publickeyinfrastructure, List.mem_singleton] at ho
  subst ho
  rw [app_free sig_known rfl (by decide)]
  exact pk_publishable h0i⟩

theorem setup_ok : RuleInv Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], fun tr' _ _ hlog => ⟨?_, by simp [Setup]⟩⟩
  have hb : bbP tr'.erase := actionAt_of_logged hlog (by simp [Setup])
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨σ.v, rfl⟩, hb⟩
  · exact ⟨rfl, rfl⟩
  · trivial
  · rfl
  · exact ⟨tuple_pub (by simp) (by simp [pub_publishable]), fun he => absurd he (pub_ne (by decide))⟩⟩

theorem h1_ok : RuleInv H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.AgSt_H0 σ.H ⟪σ.BB, σ.P, σ.v⟫))) (by simp [H_1])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨⟨x, hx⟩, hb⟩ := h
  have he := tuple_inj sig_known rfl (by simp) hx
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨-, hP, -⟩ := he
  obtain ⟨hH, -, -, hv⟩ := hwf
  refine ⟨?_, fun tr' _ _ _ => ⟨?_, by simp [H_1]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · trivial
    · exact ⟨⟨σ.v, rfl⟩, by rw [← hP]; simp [H_1], hb⟩
    · trivial
    · exact .inl (by simp [H_1])
  · intro c hc
    simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · trivial
    · exact tuple_pub (by simp) (by simp [isPub_publishable hv tr', isPub_publishable hH tr'])⟩

theorem p_ok : RuleInv P (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_IU σ.H σ.P σ.b))) (by simp [P])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [P]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨σ.S, by simp [P]⟩
    · exact .inr (by simp [P])
    · trivial
  · intro c hc
    simp only [P, List.mem_singleton] at hc
    subst hc
    exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem s1_ok : RuleInv S_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _
  obtain ⟨-, -, hv, hH⟩ := hwf
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    intro P S b' hb'
    simp [S_1] at hb'
    exact hb'.2.2
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hr : received ⟪σ.v, σ.H⟫ tr'.erase := ⟨j, σ.P, σ.S, hj _ (by simp [S_1])⟩
  have hb : ⟪σ.v, σ.H⟫.Publishable tr' :=
    tuple_pub (by simp) (by simp [isPub_publishable hv tr', isPub_publishable hH tr'])
  refine ⟨?_, by simp [S_1]⟩
  intro c hc
  simp only [S_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨tuple_pub (by simp) (by simp [pub_publishable, hb]), fun _ b he => ?_⟩
    have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true, true_and] at this
    rw [← this]; exact hr
  · refine ⟨tuple_pub (by simp) (by simp [pub_publishable, isPub_publishable hv tr']),
      fun _ b he => absurd (tuple_head he) (pub_ne (by decide))⟩⟩

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_BB0 σ.BB ⟪σ.S⟫))) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "bs", σ.bs⟫))) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "vs", σ.vs⟫))) (by simp [BB])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3
  obtain ⟨hBB, hS⟩ := h1
  have hS : σ.S = pub "S" := hS
  have hr := h2.2 hS σ.bs rfl
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · intro b hb
      have := tuple_inj sig_known rfl (by simp) hb
      simp only [List.cons.injEq, and_true, true_and] at this
      rw [← this]; exact hr
    · trivial
    · exact ⟨σ.bs, by rw [← hBB]; simp [BB]⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [BB]⟩
  intro c hc
  simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h2.1, fun he => absurd (hBB.symm.trans he) (pub_ne (by decide))⟩
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h3.1, fun he => absurd (hBB.symm.trans he) (pub_ne (by decide))⟩⟩

theorem h5_ok : RuleInv H_5 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, H_5, ActInv.inv], fun _ _ _ _ => ⟨by simp [H_5], by simp [H_5]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOutA_ok⟩
  · exact ⟨_, chanInA_ok⟩
  · exact ⟨_, chanOutIR_ok⟩
  · exact ⟨_, chanInIR_ok⟩
  · exact ⟨_, chanOutIU_ok⟩
  · exact ⟨_, chanInIU_ok⟩
  · exact ⟨_, fakeEvidence_ok⟩
  · exact ⟨_, pki_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, h1_ok⟩
  · exact ⟨_, p_ok⟩
  · exact ⟨_, s1_ok⟩
  · exact ⟨_, bb_ok⟩
  · exact ⟨_, h5_ok⟩

/-! ## The lemmas -/

/-- A `received` at a prefix, on the whole trace. -/
theorem received_prefix {b : Bytes} {trP : ProofTrace} {i : Nat} (h : received b (trP.prefix i).erase) :
    received b trP.erase := by
  obtain ⟨j, Q, S, hj⟩ := h
  rw [Trace.erase_prefix] at hj
  exact ⟨j, Q, S, (actionAt_prefix hj).2⟩

/-- A `bbP` at a prefix, on the whole trace. -/
theorem bbP_prefix {trP : ProofTrace} {i : Nat} (h : bbP (trP.prefix i).erase) : bbP trP.erase := by
  obtain ⟨m, hm⟩ := h
  rw [Trace.erase_prefix] at hm
  exact ⟨m, (actionAt_prefix hm).2⟩

/-- **`DRvoterT`**, proven with Bob DyLean's methodology: the voter publishes its ballot for
    `'P'`, which `Setup` declared as the board's `P`; the board's `End()` comes with a
    recorded ballot. -/
theorem DRvoterT_proof : DRvoterT := by
  intro tr h _ _ H b i j ⟨hi, hj, _⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, -, ⟨v, hb⟩, hpub, hbp⟩ := act_inv hinv hi
  obtain ⟨m, hm⟩ := bbP_prefix hbp
  obtain ⟨rj, hrj, -, b1, hrec⟩ := act_inv hinv hj
  by_cases he : b1 = b
  · subst he
    exact .inl ⟨pub "BB", j, rj, hrj, hrec⟩
  · exact .inr ⟨pub "BB", H, pub "P", b1, j, i, m, v, ⟨rj, hrj, hrec⟩, he, ⟨ri, hri, hpub⟩, hm, hb⟩

/-- `S_1` runs once, so `Receive_R` is logged at one index: `S_1` consumes the linear
    `AgSt_S0`, which only `Setup` stores, and `OneSetup` allows one `Setup`. -/
theorem receiveR_unique (hd : TraceDisjoint Fact Action) {tr : ExecTrace} (h : tr.Reachable transition)
    (hlin : Linear Action tr) (hres : Restrictions tr) {a b : Nat} {Q S m Q' S' m' : Bytes}
    (ha : ActionAt tr a (LAction.user (Action.Receive_R Q S m)))
    (hb : ActionAt tr b (LAction.user (Action.Receive_R Q' S' m'))) : a = b := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x S v, es[x]? = some (.st (.user (Fact.AgSt_S0 S v))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 4 := by
    intro x S v hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR, ChanIn_IR, ChanOut_IU, ChanIn_IU,
      fakeEvidence, publickeyinfrastructure, H_1, P, S_1, BB, H_5] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
    | 2, _ => simp at hf
    | 4, _ => simp at hf
    | 3, _ =>
      have hev : es[pre.length]? = some (.ev (Setup.instAt σ hs pre.length)) := hstep.event
      exact ⟨pre.length, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩,
        by simp [Setup]⟩
  have key : ∀ x Q S m, ActionAt (build es) x (LAction.user (Action.Receive_R Q S m)) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 4) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x Q S m hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR, ChanIn_IR, ChanOut_IU, ChanIn_IU,
      fakeEvidence, publickeyinfrastructure, Setup, H_1, P, BB, H_5] at hact; done)
    have hl2 : hs.length = 2 := by have := hstep.checks.1; simpa [S_1] using this
    match hs, hl2 with
    | [h1, h2], _ =>
      have hf := (hstep.prem (Prem.linear (.user (Fact.AgSt_S0 σ.S ⟪pub "empty"⟫)), h1)
        (by simp [S_1])).2
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, S_1, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a _ _ _ ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b _ _ _ hb
  obtain rfl := hres.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 4) ra rb hra hrb hla hlb).1

/-- A ballot that some party published for `P` was received by `S_1`: `P` received it on the
    undeniable channel and forwarded it on the reliable one. -/
theorem pub_received {trP : ProofTrace} (hinv : trP.Invariant) {hres : Restrictions trP.erase}
    {human Q b : Bytes} {l : Nat} (hl : ActionAt trP.erase l (LAction.user (Action.Pub human Q b))) :
    received b trP.erase := by
  obtain ⟨rl, hrl, -, hpub⟩ := act_inv hinv hl
  have hu : ∃ j, ActionAt trP.erase j (LAction.user (Action.Receive_U human Q b)) := by
    rcases hpub with hs | hr
    · exact hres.2.1 human Q b l ⟨rl, hrl, hs⟩
    · exact ⟨l, rl, hrl, hr⟩
  obtain ⟨j, hj⟩ := hu
  obtain ⟨rj, hrj, -, S, hs⟩ := act_inv hinv hj
  obtain ⟨j', hj'⟩ := hres.1 Q S b j ⟨rj, hrj, hs⟩
  exact ⟨j', Q, S, hj'⟩

/-- **`DRauth`**, proven with Bob DyLean's methodology: a recorded ballot and a published
    ballot were both received by `S_1`, which runs once. -/
theorem DRauth_proof : DRauth := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres S i _ ⟨b, BB, human, Q, b1, k, l, m, v, hk, hne, hl, _, _⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨rk, -, -, hrec⟩ := act_inv hinv hk
  obtain ⟨j1, Q1, S1, hj1⟩ := received_prefix (hrec b1 rfl)
  obtain ⟨j2, Q2, S2, hj2⟩ := pub_received hinv (hres := hres) hl
  obtain rfl := receiveR_unique hd h hlin hres hj1 hj2
  obtain ⟨ri, hri, hm1, hu⟩ := act_inv hinv hj1
  obtain ⟨ri', hri', hm2⟩ := hj2
  obtain rfl := eventLoggedAt_unique hri hri'
  exact hne (hu Q2 S2 b hm2).symm

end PR2_ShHh

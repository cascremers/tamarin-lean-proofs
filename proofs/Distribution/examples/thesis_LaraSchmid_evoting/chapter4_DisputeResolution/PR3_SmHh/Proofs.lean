/-
  (The thesis's copy of the CSF'20 theory, with the lemmas `TimelyP` and `AuthP` renamed `DRvoterT` and
  `DRauth`; the proofs are those of `Distribution/examples/csf20_disputeResolution/PR3_SmHh/Proofs.lean`.)
  Design document §16, dispute resolution (D55): the lemma `DRvoterT` of
  `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR3_SmHh.spthy` (protocol PR3 with a malicious server,
  modelled by the attacker, and an honest voter), proven with Bob DyLean's methodology, as for
  `PR3_ShHh` (`PR3ShHhProofs.lean`): the voter's ballot reaches `P` (`Chan_R_HP`), which logs
  evidence under the key that `Setup` gave the board. No hypotheses.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_SmHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace PR3_SmHh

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

def sigUsage (X : Bytes) : Usage := { type := "PR3Ltk", tag := "", data := some X }

/-- A secret key whose usage names `X`. -/
def keyOf (X l : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = Label.secret ∧ l.HasUsage (sigUsage X) tr

/-- `Setup` logged that the board's key of `P` is `pk(sk)`. -/
def bbPk (sk : Bytes) (tr : ExecTrace) : Prop :=
  ∃ m, ActionAt tr m (LAction.user (Action.BB_pkP (pub "BB") ⟪pub "pkPs", pk(sk)⟫))

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_A _ m => m.Publishable tr
    | .Auth _ m => m.Publishable tr
    | .In_A _ m => m.Publishable tr
    | .Out_IR_HP _ _ m => m.Publishable tr
    | .In_IR_HP _ _ m => m.Publishable tr
    | .Out_IR_PS _ _ m => m.Publishable tr
    | .In_IR_PS _ _ m => m.Publishable tr
    | .Ltk X l => keyOf X l tr
    | .AgSt_P0 _ v => ∃ S sk, v = ⟪S, sk⟫ ∧ bbPk sk tr.erase
    | .AgSt_BB0 BB v => BB = pub "BB" ∧ v = pub "S"
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact Bytes.Publishable.mono_fast _ _ _ hle h
      | exact lift3 hle h
      | (obtain ⟨S, sk, hv, m, hm⟩ := h; exact ⟨S, sk, hv, m, actionAt_later (Trace.erase.mono tr1 tr2 hle) hm⟩)
      | exact h

/-- What the lemmas need of the actions, mostly about the actions logged with them. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Ballot H b => ∃ P, LAction.user (Action.Send_R_HP H P b) ∈ acts
    | .Receive_R_HP _ _ b => ∃ sk, LAction.user (Action.Evidence b sg(b, sk)) ∈ acts ∧ bbPk sk tr.erase
    | .Evidence b e => (∃ P S, LAction.user (Action.Send_R_PS P S b) ∈ acts) ∨ e.Publishable tr
    | .BB_pkP _ x => ∃ sk, x = ⟪pub "pkPs", pk(sk)⟫ ∧ keyOf (pub "P") sk tr
    | .End => ∃ b, LAction.user (Action.BB_recorded (pub "BB") ⟪pub "bs", b⟫) ∈ acts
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
  have h' := Bytes.Publishable.mono_fast _ _ _ hle h
  refine ⟨fun c hc => by simp only [ChanOut_A, List.mem_singleton] at hc; subst hc; exact h', ?_⟩
  intro o ho
  simp only [ChanOut_A, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', h'])⟩

theorem chanInA_ok : RuleInv ChanIn_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Auth σ.A σ.x))) (by simp [ChanIn_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_A, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_A]⟩⟩
  intro c hc
  simp only [ChanIn_A, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem chanOutHP_ok : RuleInv ChanOut_IR_HP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_HP σ.A σ.B σ.m))) (by simp [ChanOut_IR_HP])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_HP, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_HP], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_HP, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chanInHP_ok : RuleInv ChanIn_IR_HP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_HP])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_HP, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_HP]⟩⟩
  intro c hc
  simp only [ChanIn_IR_HP, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem chanOutPS_ok : RuleInv ChanOut_IR_PS (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_PS σ.A σ.B σ.m))) (by simp [ChanOut_IR_PS])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_PS, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_PS], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_PS, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chanInPS_ok : RuleInv ChanIn_IR_PS (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_PS])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_PS, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_PS]⟩⟩
  intro c hc
  simp only [ChanIn_IR_PS, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem fakeEvidence_ok : RuleInv fakeEvidence (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.ballot, σ.evidence⟫)) (by simp [fakeEvidence])
  simp only [Prem.fact, stateInv_In] at h
  have he := tuple_args_publishable sig_known rfl h (by simp) σ.evidence (by simp)
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [fakeEvidence], by simp [fakeEvidence]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [fakeEvidence, List.mem_singleton] at ha
  subst ha
  exact .inr he⟩

theorem pki_ok : RuleInv publickeyinfrastructure (fun σ _ => (fun _ => Label.secret, sigUsage σ.X)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, publickeyinfrastructure, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h0i := h0.1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [publickeyinfrastructure, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · trivial
  · intro o ho
    simp only [publickeyinfrastructure, List.mem_singleton] at ho
    subst ho
    rw [app_free sig_known rfl (by decide)]
    exact pk_publishable h0i⟩

theorem setup_ok : RuleInv Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "P") σ.skP))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOf (pub "P") σ.skP tr := hk
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals try trivial
    exact ⟨σ.skP, rfl, hk⟩
  · have hb : bbPk σ.skP tr'.erase := actionAt_of_logged hlog (by simp [Setup])
    have hk' := lift3 hle hk
    intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · trivial
    · exact ⟨rfl, rfl⟩
    · exact ⟨pub "S", σ.skP, rfl, hb⟩
    · rw [app_free sig_known rfl (by decide)]
      exact tuple_pub (by simp) (by simp [pub_publishable, pk_publishable hk'.1])
  · intro o ho
    simp only [Setup, List.mem_singleton] at ho
    subst ho
    exact tuple_pub (by simp) (by simp [pub_publishable, tuple])⟩

theorem h1_ok : RuleInv H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _
  obtain ⟨hH, -, -, hv⟩ := hwf
  refine ⟨?_, fun tr' _ _ _ => ⟨?_, by simp [H_1]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · exact ⟨σ.P, by simp [H_1]⟩
    · trivial
  · intro c hc
    simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · trivial
    · exact tuple_pub (by simp) (by simp [isPub_publishable hv tr', isPub_publishable hH tr'])⟩

theorem p_ok : RuleInv P (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.AgSt_P0 σ.P ⟪σ.S, σ.skP⟫))) (by simp [P])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨S, sk, hv, hb⟩ := h
  have he := tuple_inj sig_known rfl (by simp) hv
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨-, rfl⟩ := he
  obtain ⟨-, -, -, hH, hvp⟩ := hwf
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [P]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨σ.skP, by simp [P], hb⟩
    · exact .inl ⟨σ.P, σ.S, by simp [P]⟩
    · trivial
  · intro c hc
    simp only [P, List.mem_singleton] at hc
    subst hc
    exact tuple_pub (by simp) (by simp [isPub_publishable hvp tr', isPub_publishable hH tr'])⟩

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_BB0 σ.BB ⟪σ.S⟫))) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.S, ⟪pub "bs", σ.bs⟫⟫)) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.S, ⟪pub "vs", σ.vs⟫⟫)) (by simp [BB])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  obtain ⟨hBB, -⟩ := h1
  have h2 := tuple_args_publishable sig_known rfl h2 (by simp) ⟪pub "bs", σ.bs⟫ (by simp)
  have h3 := tuple_args_publishable sig_known rfl h3 (by simp) ⟪pub "vs", σ.vs⟫ (by simp)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · trivial
    · exact ⟨σ.bs, by rw [← hBB]; simp [BB]⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [BB]⟩
  intro c hc
  simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Bytes.Publishable.mono_fast _ _ _ hle h2
  · exact Bytes.Publishable.mono_fast _ _ _ hle h3⟩

theorem h5_ok : RuleInv H_5 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, H_5, ActInv.inv], fun _ _ _ _ => ⟨by simp [H_5], by simp [H_5]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOutA_ok⟩
  · exact ⟨_, chanInA_ok⟩
  · exact ⟨_, chanOutHP_ok⟩
  · exact ⟨_, chanInHP_ok⟩
  · exact ⟨_, chanOutPS_ok⟩
  · exact ⟨_, chanInPS_ok⟩
  · exact ⟨_, fakeEvidence_ok⟩
  · exact ⟨_, pki_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, h1_ok⟩
  · exact ⟨_, p_ok⟩
  · exact ⟨_, bb_ok⟩
  · exact ⟨_, h5_ok⟩

/-! ## The lemmas -/

/-- A `bbPk` at a prefix, on the whole trace. -/
theorem bbPk_prefix {sk : Bytes} {trP : ProofTrace} {i : Nat} (h : bbPk sk (trP.prefix i).erase) :
    bbPk sk trP.erase := by
  obtain ⟨m, hm⟩ := h
  rw [Trace.erase_prefix] at hm
  exact ⟨m, (actionAt_prefix hm).2⟩

/-- **`DRvoterT`**, proven with Bob DyLean's methodology: the voter's ballot reaches `P`
    (`Chan_R_HP`), which logs evidence for it under the key that `Setup` gave the board; the
    board's `End()` comes with a recorded ballot. -/
theorem DRvoterT_proof : DRvoterT := by
  intro tr h _ hres H b i j ⟨hi, hj, _⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, -, Q, hsend⟩ := act_inv hinv hi
  obtain ⟨j', hj'⟩ := hres.1 H Q b i ⟨ri, hri, hsend⟩
  obtain ⟨rj', hrj', -, sk, hev, hbk⟩ := act_inv hinv hj'
  obtain ⟨m, hm⟩ := bbPk_prefix hbk
  obtain ⟨rj, hrj, -, b1, hrec⟩ := act_inv hinv hj
  by_cases he : b1 = b
  · subst he
    exact .inl ⟨pub "BB", j, rj, hrj, hrec⟩
  · exact .inr ⟨pub "BB", b1, j, j', sk, m, ⟨rj, hrj, hrec⟩, he, ⟨rj', hrj', hev⟩, hm⟩

end PR3_SmHh

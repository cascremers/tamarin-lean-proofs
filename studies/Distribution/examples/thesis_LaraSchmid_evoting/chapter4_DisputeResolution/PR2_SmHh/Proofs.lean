/-
  (The thesis's copy of the CSF'20 theory, with the lemmas `TimelyP` and `AuthP` renamed `DRvoterT` and
  `DRauth`; the proofs are those of `Distribution/examples/csf20_disputeResolution/PR2_SmHh/Proofs.lean`.)
  Design document §16, dispute resolution (D55): the lemma `DRvoterT` of
  `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR2_SmHh.spthy` (protocol PR2 with a malicious server,
  modelled by the attacker, and an honest voter), proven with Bob DyLean's methodology, as for
  `PR2_ShHh` (`PR2ShHhProofs.lean`): the voter publishes its ballot for `'P'`, which `Setup`
  declared as the board's `P`. No hypotheses.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR2_SmHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace PR2_SmHh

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

/-- `Setup` logged that the board's `P` is `'P'`. -/
def bbP (tr : ExecTrace) : Prop :=
  ∃ m, ActionAt tr m (LAction.user (Action.BB_P (pub "BB") ⟪pub "Ps", pub "P"⟫))

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_A _ m => m.Publishable tr
    | .Auth _ m => m.Publishable tr
    | .In_A _ m => m.Publishable tr
    | .Out_IR _ _ m => m.Publishable tr
    | .In_IR _ _ m => m.Publishable tr
    | .Out_IU _ _ m => m.Publishable tr
    | .In_IU _ _ m => m.Publishable tr
    | .AgSt_H0 _ v => (∃ x, v = ⟪pub "BB", pub "P", x⟫) ∧ bbP tr.erase
    | .AgSt_BB0 BB v => BB = pub "BB" ∧ v = pub "S"
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact Bytes.Publishable.mono_fast _ _ _ hle h
      | (obtain ⟨hv, m, hm⟩ := h; exact ⟨hv, m, actionAt_later (Trace.erase.mono tr1 tr2 hle) hm⟩)
      | exact h

/-- What the lemmas need of the actions, mostly about the actions logged with them. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Ballot H b => (∃ v, b = ⟪v, H⟫) ∧ LAction.user (Action.Pub H (pub "P") b) ∈ acts ∧ bbP tr.erase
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
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], fun tr' _ _ hlog => ⟨?_, ?_⟩⟩
  · have hb : bbP tr'.erase := actionAt_of_logged hlog (by simp [Setup])
    intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨⟨σ.v, rfl⟩, hb⟩
    · exact ⟨rfl, rfl⟩
    · trivial
    · exact tuple_pub (by simp) (by simp [pub_publishable])
  · intro o ho
    simp only [Setup, List.mem_singleton] at ho
    subst ho
    exact tuple_pub (by simp) (by simp [pub_publishable, tuple])⟩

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
    · trivial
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
    · trivial
    · trivial
    · trivial
  · intro c hc
    simp only [P, List.mem_singleton] at hc
    subst hc
    exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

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
  · exact ⟨_, chanOutIR_ok⟩
  · exact ⟨_, chanInIR_ok⟩
  · exact ⟨_, chanOutIU_ok⟩
  · exact ⟨_, chanInIU_ok⟩
  · exact ⟨_, fakeEvidence_ok⟩
  · exact ⟨_, pki_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, h1_ok⟩
  · exact ⟨_, p_ok⟩
  · exact ⟨_, bb_ok⟩
  · exact ⟨_, h5_ok⟩

/-! ## The lemmas -/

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

end PR2_SmHh

/-
  (The thesis's copy of the CSF'20 theory, with the lemmas `TimelyP` and `AuthP` renamed `DRvoterT` and
  `DRauth`; the proofs are those of `Distribution/examples/csf20_disputeResolution/PR4_ShHh/Proofs.lean`.)
  Design document §16, dispute resolution (D55): the lemmas `onlyonce1`–`onlyonce7`,
  `DRvoterT` and `DRauth` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR4_ShHh.spthy` (protocol PR4,
  honest server and voter), proven with Bob DyLean's methodology, as for PR7
  (`PR7ShHhProofs.lean`). In PR4 a proxy `P` forwards the voter's ballot to `S` and `S`'s
  signature back to the voter, on reliable channels (`Chan_R_HP`, `Chan_R_PS`, `Chan_R_SP`,
  `Chan_R_PH`):
  * the signature predicate of `S`'s key: an `S_1` step logged `S1()` and received the
    signed ballot, at the same index;
  * `P`'s `Receive_R_HP` is logged with `P()` and `Send_R_PS`; `S_1`'s `Receive_R_PS` with
    `S1()` and `Send_R_SP` of its signature under the key that `Setup` gave the board.
  Each step runs once (`onlyonce1`–`onlyonce7`), through the origin lemmas, hence
  `TraceDisjoint`; `DRvoterT` uses that `P` runs once, `DRauth` that `S_1` does.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace PR4_ShHh

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

def sigUsage (X : Bytes) : Usage := { type := "PR4Ltk", tag := "", data := some X }

/-- An `S_1` step logged `S1()` and received the ballot `b`, at the same index. -/
def s1With (b : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j P S, ActionAt tr j (LAction.user Action.S1) ∧ ActionAt tr j (LAction.user (Action.Receive_R_PS P S b))

theorem s1With_later {b : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : s1With b tr1) : s1With b tr2 :=
  let ⟨j, P, S, h1, h2⟩ := h; ⟨j, P, S, actionAt_later hle h1, actionAt_later hle h2⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := ∀ X, u = sigUsage X → s1With m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h X hX
    exact s1With_later (Trace.erase.mono tr1 tr2 hle) (h X hX)
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A message `m` on the authentic channel of `X`: publishable, and a ballot from `'S'` was
    received by an `S_1` step. -/
def authInv (X m : Bytes) (tr : ProofTrace) : Prop :=
  m.Publishable tr ∧ (X = pub "S" → ∀ b, m = ⟪pub "bs", b⟫ → s1With b tr.erase)

theorem authInv_later {X m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : authInv X m tr1) :
    authInv X m tr2 :=
  ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1,
    fun hX b hb => s1With_later (Trace.erase.mono tr1 tr2 hle) (h.2 hX b hb)⟩

/-- A secret key whose usage names `X`. -/
def keyOf (X l : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = Label.secret ∧ l.HasUsage (sigUsage X) tr

theorem keyOf_later {X l : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyOf X l tr1) :
    keyOf X l tr2 := lift3 hle h

/-- `Setup` logged that the board's key of `S` is `pk(sk)`. -/
def bbPk (sk : Bytes) (tr : ExecTrace) : Prop :=
  ∃ m, ActionAt tr m (LAction.user (Action.BBpkS (pub "BB") ⟪pub "pkS", pk(sk)⟫))

/-- The voter `H` sent the ballot `b` to some `P`. -/
def sentBy (H b : Bytes) (tr : ExecTrace) : Prop :=
  ∃ P j, ActionAt tr j (LAction.user (Action.Send_R_HP H P b))

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_A X m => authInv X m tr
    | .Auth X m => authInv X m tr
    | .In_A X m => authInv X m tr
    | .Out_IR_HP _ _ m => m.Publishable tr
    | .In_IR_HP _ _ m => m.Publishable tr
    | .Out_IR_PS _ _ m => m.Publishable tr
    | .In_IR_PS _ _ m => m.Publishable tr
    | .Out_IR_SP _ _ m => m.Publishable tr
    | .In_IR_SP _ _ m => m.Publishable tr
    | .Out_IR_PH _ _ m => m.Publishable tr
    | .In_IR_PH _ _ m => m.Publishable tr
    | .Ltk X l => keyOf X l tr
    | .AgSt_S0 S v => S = pub "S" ∧ keyOf S v tr ∧ bbPk v tr.erase
    | .AgSt_BB0 BB v => BB = pub "BB" ∧ v = pub "S"
    | .AgSt_H1 H x => ∃ BB P v, x = ⟪BB, P, v⟫ ∧ sentBy H ⟪v, H⟫ tr.erase
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact authInv_later hle h
      | exact Bytes.Publishable.mono_fast _ _ _ hle h
      | exact keyOf_later hle h
      | (obtain ⟨hS, hk, m, hm⟩ := h
         exact ⟨hS, keyOf_later hle hk, m, actionAt_later (Trace.erase.mono tr1 tr2 hle) hm⟩)
      | (obtain ⟨BB, P, v, hx, P', j, hj⟩ := h
         exact ⟨BB, P, v, hx, P', j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩)
      | exact h

/-- What the lemmas need of the actions, mostly about the actions logged with them. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .BB_recorded _ m => ∀ b, m = ⟪pub "bs", b⟫ → s1With b tr.erase
    | .Evidence _ e => e.Publishable tr
    | .BBpkS _ x => ∃ sk, x = ⟪pub "pkS", pk(sk)⟫ ∧ keyOf (pub "S") sk tr
    | .Ballot H b => ∃ P, LAction.user (Action.Send_R_HP H P b) ∈ acts
    | .Receive_R_HP _ P b => (∀ H P b', LAction.user (Action.Receive_R_HP H P b') ∈ acts → b' = b) ∧
        LAction.user Action.P ∈ acts ∧ ∃ S, LAction.user (Action.Send_R_PS P S b) ∈ acts
    | .Receive_R_PS P S b => (∀ P S b', LAction.user (Action.Receive_R_PS P S b') ∈ acts → b' = b) ∧
        LAction.user Action.S1 ∈ acts ∧
        ∃ sk, LAction.user (Action.Send_R_SP S P sg(b, sk)) ∈ acts ∧ bbPk sk tr.erase
    | .Receive_R_SP _ P c => ∃ H, LAction.user (Action.Send_R_PH P H c) ∈ acts
    | .Receive_R_PH _ H c => ∃ b, LAction.user (Action.Evidence b c) ∈ acts ∧ sentBy H b tr.erase
    | .End => ∃ b, LAction.user (Action.BB_recorded (pub "BB") ⟪pub "bs", b⟫) ∈ acts
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages -/

theorem secret_not_pub' {tr : ExecTrace} (h : Label.CanFlow Label.secret Label.pub tr) : False :=
  Label.not_isCorrupt_secret tr (corrupt_of_canFlow h)

/-- A secret key has exactly its usage. -/
theorem keyOf_usage {X l : Bytes} {tr : ProofTrace} (h : keyOf X l tr) : l.usage tr = sigUsage X := by
  rcases h.2.2 with hu | hu
  · exact hu
  · exact (secret_not_pub' (by rw [← h.2.1]; exact hu)).elim

/-! ## The rules keep the invariant -/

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

theorem chanOutSP_ok : RuleInv ChanOut_IR_SP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_SP σ.A σ.B σ.m))) (by simp [ChanOut_IR_SP])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_SP, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_SP], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_SP, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chanInSP_ok : RuleInv ChanIn_IR_SP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_SP])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_SP, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_SP]⟩⟩
  intro c hc
  simp only [ChanIn_IR_SP, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem chanOutPH_ok : RuleInv ChanOut_IR_PH (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_PH σ.A σ.B σ.m))) (by simp [ChanOut_IR_PH])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_PH, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_PH], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_PH, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chanInPH_ok : RuleInv ChanIn_IR_PH (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_PH])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_PH, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_PH]⟩⟩
  intro c hc
  simp only [ChanIn_IR_PH, List.mem_singleton] at hc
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
  exact he⟩

theorem pki_ok : RuleInv publickeyinfrastructure (fun σ _ => (fun _ => Label.secret, sigUsage σ.X)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, publickeyinfrastructure, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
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
    exact pk_publishable h0.1⟩

theorem setup_ok : RuleInv Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "S") σ.skS))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hk
  have hpk : pk(σ.skS) = node "pk" [σ.skS] := app_free sig_known rfl (by decide)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    exact ⟨σ.skS, rfl, hk⟩
  intro tr' hle _ hlog
  have hk' := keyOf_later hle hk
  have hb : bbPk σ.skS tr'.erase := actionAt_of_logged hlog (by simp [Setup])
  have hpkp : pk(σ.skS).Publishable tr' := by rw [hpk]; exact pk_publishable hk'.1
  refine ⟨?_, by simp [Setup]⟩
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · exact ⟨rfl, rfl⟩
  · trivial
  · trivial
  · exact ⟨rfl, hk', hb⟩
  · exact ⟨tuple_pub (by simp) (by simp [pub_publishable, hpkp]), fun he => absurd he (pub_ne (by decide))⟩⟩

theorem h1_ok : RuleInv H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _
  obtain ⟨hH, -, -, hv⟩ := hwf
  refine ⟨?_, fun tr' _ _ hlog => ⟨?_, by simp [H_1]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · trivial
    · exact ⟨σ.P, by simp [H_1]⟩
    · trivial
    · trivial
  · obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.Send_R_HP σ.H σ.P ⟪σ.v, σ.H⟫)
      (by simp [H_1])
    intro c hc
    simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨σ.BB, σ.P, σ.v, rfl, σ.P, j, hj⟩
    · exact tuple_pub (by simp) (by simp [isPub_publishable hv tr', isPub_publishable hH tr'])⟩

theorem p_ok : RuleInv P (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_IR_HP σ.H σ.P σ.b))) (by simp [P])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [P]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨fun H Q b' hb' => ?_, by simp [P], σ.S, by simp [P]⟩
      simp [P] at hb'
      exact hb'.2.2
    · trivial
    · trivial
  · intro c hc
    simp only [P, List.mem_singleton] at hc
    subst hc
    exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem s1_ok : RuleInv S_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S ⟪σ.skS⟫))) (by simp [S_1])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hS, hk, hbk⟩ := h1
  have hk : keyOf σ.S σ.skS tr := hk
  have hbk : bbPk σ.skS tr.erase := hbk
  obtain ⟨-, -, -, hwv, hwH⟩ := hwf
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨fun Q S b' hb' => ?_, by simp [S_1], σ.skS, by simp [S_1], hbk⟩
      simp [S_1] at hb'
      exact hb'.2.2
    · trivial
    · trivial
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hs1 : s1With ⟪σ.v, σ.H⟫ tr'.erase :=
    ⟨j, σ.P, σ.S, hj _ (by simp [S_1]), hj _ (by simp [S_1])⟩
  have hk' := keyOf_later hle hk
  have hb : ⟪σ.v, σ.H⟫.Publishable tr' :=
    tuple_pub (by simp) (by simp [isPub_publishable hwv tr', isPub_publishable hwH tr'])
  refine ⟨?_, by simp [S_1]⟩
  intro c hc
  simp only [S_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · show sg(⟪σ.v, σ.H⟫, σ.skS).Publishable tr'
    rw [app_free sig_known rfl (by decide)]
    refine recSig_publishable (by decide) (by decide) hb hk'.1 (.inl ?_)
    rw [keyOf_usage hk']
    intro X hX
    exact hs1
  · refine ⟨tuple_pub (by simp) (by simp [pub_publishable, hb]), fun _ b he => ?_⟩
    have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true, true_and] at this
    rw [← this]; exact hs1
  · exact ⟨tuple_pub (by simp) (by simp [pub_publishable, isPub_publishable hwv tr']),
      fun _ b he => absurd (tuple_head he) (pub_ne (by decide))⟩⟩

theorem p2_ok : RuleInv P_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_IR_SP σ.S σ.P σ.c))) (by simp [P_2])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [P_2]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [P_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨σ.H, by simp [P_2]⟩
    · trivial
    · trivial
  · intro c hc
    simp only [P_2, List.mem_singleton] at hc
    subst hc
    exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem h2_ok : RuleInv H_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_H1 σ.H ⟪σ.BB, σ.P, σ.v⟫))) (by simp [H_2])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_IR_PH σ.P σ.H σ.c))) (by simp [H_2])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨BB, Q, v, hx, hsent⟩ := h1
  have he := tuple_inj sig_known rfl (by simp) hx
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨-, -, rfl⟩ := he
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [H_2, FactInv.inv], by simp [H_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [H_2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨_, by simp [H_2], hsent⟩
  · exact h2
  · trivial⟩

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_BB0 σ.BB ⟪σ.S⟫))) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "bs", σ.bs⟫))) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "vs", σ.vs⟫))) (by simp [BB])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3
  obtain ⟨hBB, hS⟩ := h1
  have hS : σ.S = pub "S" := hS
  have hs1 := h2.2 hS σ.bs rfl
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · intro b hb
      have := tuple_inj sig_known rfl (by simp) hb
      simp only [List.cons.injEq, and_true, true_and] at this
      rw [← this]; exact hs1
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
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOutA_ok⟩
  · exact ⟨_, chanInA_ok⟩
  · exact ⟨_, chanOutHP_ok⟩
  · exact ⟨_, chanInHP_ok⟩
  · exact ⟨_, chanOutPS_ok⟩
  · exact ⟨_, chanInPS_ok⟩
  · exact ⟨_, chanOutSP_ok⟩
  · exact ⟨_, chanInSP_ok⟩
  · exact ⟨_, chanOutPH_ok⟩
  · exact ⟨_, chanInPH_ok⟩
  · exact ⟨_, fakeEvidence_ok⟩
  · exact ⟨_, pki_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, h1_ok⟩
  · exact ⟨_, p_ok⟩
  · exact ⟨_, s1_ok⟩
  · exact ⟨_, p2_ok⟩
  · exact ⟨_, h2_ok⟩
  · exact ⟨_, bb_ok⟩
  · exact ⟨_, h5_ok⟩

/-! ## The lemmas -/

/-- **`onlyonce1`**: the voter votes once: `H_1` consumes the linear `AgSt_H0`, which only `Setup` stores, and `OneSetup` allows one `Setup`. -/
theorem onlyonce1_proof : onlyonce1 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩

  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x X v, es[x]? = some (.st (.user (Fact.AgSt_H0 X v))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 1 := by
    intro x X v hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 1, _ => simp at hf
    | 2, _ => simp at hf
    | 3, _ => simp at hf
    | 4, _ => simp at hf
    | 5, _ => simp at hf
    | 0, _ =>
      have hev : es[pre.length]? = some (.ev (Setup.instAt σ hs pre.length)) := hstep.event
      exact ⟨pre.length, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩,
        by simp [Setup]⟩
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.H1) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hact; done)
    have hln : hs.length = 1 := by have := hstep.checks.1; simpa [H_1] using this
    match hs, hln with
    | [h1], _ =>
      have hf := (hstep.prem (Prem.linear (.user (Fact.AgSt_H0 σ.H ⟪σ.BB, σ.P, σ.v⟫)), h1) (by simp [H_1])).2
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, H_1, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1) ra rb hra hrb hla hlb).1

/-- **`onlyonce2`**: the voter receives the answer once: `H_2` consumes `AgSt_H1`, which only `H_1` stores. -/
theorem onlyonce2_proof : onlyonce2 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  have hu := onlyonce1_proof tr h hlin hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x X v, es[x]? = some (.st (.user (Fact.AgSt_H1 X v))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.H1) ∧ x = e + 1 := by
    intro x X v hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hm; done)
    simp only [H_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 1, _ => simp at hf
    | 0, _ =>
      have hev : es[pre.length]? = some (.ev (H_1.instAt σ hs pre.length)) := hstep.event
      exact ⟨pre.length, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, H_1]⟩,
        by simp [H_1]⟩
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.H2) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1) ∧
        ActionAt (build es) e (LAction.user Action.H1) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [H_2] using this
    match hs, hln with
    | [h1, h2], _ =>
      have hf := (hstep.prem (Prem.linear (.user (Fact.AgSt_H1 σ.H ⟪σ.BB, σ.P, σ.v⟫)), h1) (by simp [H_2])).2
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, H_2, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hu ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1) ra rb hra hrb hla hlb).1

/-- **`onlyonce3`**: `P` forwards a ballot once: it consumes `AgSt_P0`, which only `Setup` stores. -/
theorem onlyonce3_proof : onlyonce3 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩

  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x X v, es[x]? = some (.st (.user (Fact.AgSt_P0 X v))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 3 := by
    intro x X v hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
    | 3, _ => simp at hf
    | 4, _ => simp at hf
    | 5, _ => simp at hf
    | 2, _ =>
      have hev : es[pre.length]? = some (.ev (Setup.instAt σ hs pre.length)) := hstep.event
      exact ⟨pre.length, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩,
        by simp [Setup]⟩
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.P) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 3) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [P] using this
    match hs, hln with
    | [h1, h2], _ =>
      have hf := (hstep.prem (Prem.linear (.user (Fact.AgSt_P0 σ.P ⟪σ.S⟫)), h1) (by simp [P])).2
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, P, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 3) ra rb hra hrb hla hlb).1

/-- **`onlyonce4`**: `P` forwards an answer once: it consumes `AgSt_P1`, which only `Setup` stores. -/
theorem onlyonce4_proof : onlyonce4 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩

  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x X v, es[x]? = some (.st (.user (Fact.AgSt_P1 X v))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 4 := by
    intro x X v hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
    | 2, _ => simp at hf
    | 4, _ => simp at hf
    | 5, _ => simp at hf
    | 3, _ =>
      have hev : es[pre.length]? = some (.ev (Setup.instAt σ hs pre.length)) := hstep.event
      exact ⟨pre.length, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩,
        by simp [Setup]⟩
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.P2) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 4) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [P_2] using this
    match hs, hln with
    | [h1, h2], _ =>
      have hf := (hstep.prem (Prem.linear (.user (Fact.AgSt_P1 σ.P ⟪σ.H⟫)), h1) (by simp [P_2])).2
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, P_2, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 4) ra rb hra hrb hla hlb).1

/-- **`onlyonce5`**: `S_1` runs once: it consumes `AgSt_S0`, which only `Setup` stores. -/
theorem onlyonce5_proof : onlyonce5 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩

  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x X v, es[x]? = some (.st (.user (Fact.AgSt_S0 X v))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 5 := by
    intro x X v hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
    | 2, _ => simp at hf
    | 3, _ => simp at hf
    | 5, _ => simp at hf
    | 4, _ =>
      have hev : es[pre.length]? = some (.ev (Setup.instAt σ hs pre.length)) := hstep.event
      exact ⟨pre.length, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩,
        by simp [Setup]⟩
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.S1) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 5) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [S_1] using this
    match hs, hln with
    | [h1, h2], _ =>
      have hf := (hstep.prem (Prem.linear (.user (Fact.AgSt_S0 σ.S ⟪σ.skS⟫)), h1) (by simp [S_1])).2
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, S_1, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 5) ra rb hra hrb hla hlb).1

/-- **`onlyonce6`**: the voter verifies once: `H_5` consumes `AgSt_H2`, which only `H_2` stores. -/
theorem onlyonce6_proof : onlyonce6 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩
  have hu := onlyonce2_proof tr h hlin hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x X v, es[x]? = some (.st (.user (Fact.AgSt_H2 X v))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.H2) ∧ x = e + 1 := by
    intro x X v hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hm; done)
    simp only [H_2, List.length_cons, List.length_nil] at hc hf
    match c, hc with

    | 0, _ =>
      have hev : es[pre.length]? = some (.ev (H_2.instAt σ hs pre.length)) := hstep.event
      exact ⟨pre.length, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, H_2]⟩,
        by simp [H_2]⟩
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.H5) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 1) ∧
        ActionAt (build es) e (LAction.user Action.H2) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hact; done)
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [H_5] using this
    match hs, hln with
    | [h1, h2], _ =>
      have hf := (hstep.prem (Prem.linear (.user (Fact.AgSt_H2 σ.H ⟪σ.BB, σ.P, σ.v, σ.c⟫)), h1) (by simp [H_5])).2
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, H_5, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hu ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 1) ra rb hra hrb hla hlb).1

/-- **`onlyonce7`**: the board ends once: it consumes `AgSt_BB0`, which only `Setup` stores. -/
theorem onlyonce7_proof : onlyonce7 := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres a b ⟨ha, hb⟩

  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
  have hl := (linear_build hd es).1 hlin
  have st : ∀ x X v, es[x]? = some (.st (.user (Fact.AgSt_BB0 X v))) →
      ∃ e, ActionAt (build es) e (LAction.user Action.Setup) ∧ x = e + 2 := by
    intro x X v hx
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hm; done)
    simp only [Setup, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 2, _ => simp at hf
    | 3, _ => simp at hf
    | 4, _ => simp at hf
    | 5, _ => simp at hf
    | 1, _ =>
      have hev : es[pre.length]? = some (.ev (Setup.instAt σ hs pre.length)) := hstep.event
      exact ⟨pre.length, (actionAt_build hd es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Setup]⟩,
        by simp [Setup]⟩
  have key : ∀ x, ActionAt (build es) x (LAction.user Action.End) →
      ∃ ri e, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (e + 2) ∧
        ActionAt (build es) e (LAction.user Action.Setup) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, P, S_1, P_2, H_2, BB, H_5] at hact; done)
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [BB] using this
    match hs, hln with
    | [h1, h2, h3], _ =>
      have hf := (hstep.prem (Prem.linear (.user (Fact.AgSt_BB0 σ.BB ⟪σ.S⟫)), h1) (by simp [BB])).2
      obtain ⟨e, he, rfl⟩ := st _ _ _ hf
      exact ⟨_, e, hri, by simp [Rule.instAt, mkInstance, BB, Prem.isLinear], he⟩
  obtain ⟨ra, ea, hra, hla, hsa⟩ := key a ha
  obtain ⟨rb, eb, hrb, hlb, hsb⟩ := key b hb
  obtain rfl := hres.2.2.2.2.1 ea eb ⟨hsa, hsb⟩
  exact (hl a b 0 0 (ea + 2) ra rb hra hrb hla hlb).1

theorem s1With_prefix {b : Bytes} {trP : ProofTrace} {i : Nat} (h : s1With b (trP.prefix i).erase) :
    s1With b trP.erase := by
  obtain ⟨j, H, S, h1, h2⟩ := h
  rw [Trace.erase_prefix] at h1 h2
  exact ⟨j, H, S, (actionAt_prefix h1).2, (actionAt_prefix h2).2⟩

theorem bbPk_prefix {sk : Bytes} {trP : ProofTrace} {i : Nat} (h : bbPk sk (trP.prefix i).erase) :
    bbPk sk trP.erase := by
  obtain ⟨m, hm⟩ := h
  rw [Trace.erase_prefix] at hm
  exact ⟨m, (actionAt_prefix hm).2⟩

theorem sentBy_prefix {H b : Bytes} {trP : ProofTrace} {i : Nat} (h : sentBy H b (trP.prefix i).erase) :
    sentBy H b trP.erase := by
  obtain ⟨P, j, hj⟩ := h
  rw [Trace.erase_prefix] at hj
  exact ⟨P, j, (actionAt_prefix hj).2⟩

/-- **`DRauth`**, proven with Bob DyLean's methodology: evidence `sg(b, skS)` for the key of
    `BBpkS` was signed by `S_1` for the ballot `b` (the key is secret), a recorded ballot was
    received by `S_1`, and `S_1` runs once. -/
theorem DRauth_proof : DRauth := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres S i _ ⟨b, BB, b1, skS, k, l, m, hk, hne, hl, hm⟩
  have hu := onlyonce5_proof tr h hlin hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  have hpk : ∀ x : Bytes, pk(x) = node "pk" [x] := fun _ => app_free sig_known rfl (by decide)
  obtain ⟨rm, hrm, hmm⟩ := hm
  obtain ⟨sk, hx, hkm⟩ := Trace.eventInv_of_eventLoggedAt rm m trP hinv hrm _ hmm
  have hsk : skS = sk := by
    have := tuple_inj sig_known rfl (by simp) hx
    simp only [List.cons.injEq, and_true, true_and, hpk] at this
    have := (node_inj this).2
    simpa using this
  subst hsk
  obtain ⟨rl, hrl, hml⟩ := hl
  have hev : sg(b, skS).Publishable (trP.prefix l) :=
    Trace.eventInv_of_eventLoggedAt rl l trP hinv hrl _ hml
  rw [app_free sig_known rfl (by decide)] at hev
  have hskl : skS.Invariant (trP.prefix l) := ((node_Invariant _ _ _).1 hev.1).1 skS (by simp)
  obtain ⟨-, hsig⟩ := recSig_inv (by decide) (by decide) hev
  have hwl := Bytes.wellFormed_of_invariant _ _ hskl
  have hwm := Bytes.wellFormed_of_invariant _ _ hkm.1
  have hlab : skS.label (trP.prefix l) = Label.secret := by
    rw [Bytes.label.mono _ _ _ (Trace.prefix_le trP l) hwl,
      ← Bytes.label.mono _ _ _ (Trace.prefix_le trP m) hwm, hkm.2.1]
  have husg : skS.usage (trP.prefix l) = sigUsage (pub "S") := by
    rw [Bytes.usage.mono _ _ _ (Trace.prefix_le trP l) hwl,
      ← Bytes.usage.mono _ _ _ (Trace.prefix_le trP m) hwm, keyOf_usage hkm]
  have hsb : s1With b trP.erase := by
    rcases hsig with hs | hp
    · rw [husg] at hs; exact s1With_prefix (hs _ rfl)
    · exact (secret_not_pub' (by rw [← hlab]; exact hp.2)).elim
  obtain ⟨rk, hrk, hmk⟩ := hk
  have hsb1 : s1With b1 trP.erase :=
    s1With_prefix (Trace.eventInv_of_eventLoggedAt rk k trP hinv hrk _ hmk b1 rfl)
  obtain ⟨j, H, S', hj1, hj2⟩ := hsb
  obtain ⟨j', H', S'', hj1', hj2'⟩ := hsb1
  obtain rfl := hu j j' ⟨hj1, hj1'⟩
  obtain ⟨ri, hri, hmem⟩ := hj2
  obtain ⟨ri', hri', hmem'⟩ := hj2'
  obtain rfl := eventLoggedAt_unique hri hri'
  exact hne ((Trace.eventInv_of_eventLoggedAt ri j trP hinv hri _ hmem).1 H' S'' b1 hmem')

/-- **`DRvoterT`**, proven with Bob DyLean's methodology: the voter's ballot reaches `P` and
    `S_1`, whose signature reaches the voter through `P`; the voter logs evidence for its own
    ballot, which reached `P` too, and `P` runs once, so it is the same ballot. -/
theorem DRvoterT_proof : DRvoterT := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres H b i j ⟨hi, hj, _⟩
  have hu := onlyonce3_proof tr h hlin hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  have act_inv : ∀ {i : Nat} {a : Action}, ActionAt trP.erase i (LAction.user a) →
      ∃ ri : RuleInstance Action, trP.erase.EventLoggedAt ri i ∧ LAction.user a ∈ ri.actions ∧
        ActInv.inv a ri.actions (trP.prefix i) := by
    intro i a ⟨ri, hri, hmem⟩
    exact ⟨ri, hri, hmem, Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem⟩
  obtain ⟨ri, hri, -, Q, hsend⟩ := act_inv hi
  obtain ⟨j1, hj1⟩ := hres.1 H Q b i ⟨ri, hri, hsend⟩
  obtain ⟨r1, hr1, hm1, -, hp1, S, hsend1⟩ := act_inv hj1
  obtain ⟨j2, hj2⟩ := hres.2.1 Q S b j1 ⟨r1, hr1, hsend1⟩
  obtain ⟨r2, hr2, -, -, -, sk, hsend2, hbk⟩ := act_inv hj2
  obtain ⟨j3, hj3⟩ := hres.2.2.1 S Q sg(b, sk) j2 ⟨r2, hr2, hsend2⟩
  obtain ⟨r3, hr3, -, H', hsend3⟩ := act_inv hj3
  obtain ⟨j4, hj4⟩ := hres.2.2.2.1 Q H' sg(b, sk) j3 ⟨r3, hr3, hsend3⟩
  obtain ⟨r4, hr4, -, b', hev, hsent⟩ := act_inv hj4
  obtain ⟨Q', j5, hj5⟩ := sentBy_prefix hsent
  obtain ⟨j6, hj6⟩ := hres.1 H' Q' b' j5 hj5
  obtain ⟨r6, hr6, hm6, -, hp6, -⟩ := act_inv hj6
  obtain rfl := hu j1 j6 ⟨⟨r1, hr1, hp1⟩, ⟨r6, hr6, hp6⟩⟩
  obtain rfl := eventLoggedAt_unique hr1 hr6
  have hbb : b' = b := (Trace.eventInv_of_eventLoggedAt r1 j1 trP hinv hr1 _ hm1).1 H' Q' b' hm6
  subst hbb
  obtain ⟨m, hm⟩ := bbPk_prefix hbk
  obtain ⟨rj, hrj, -, b1, hrec⟩ := act_inv hj
  by_cases he : b1 = b'
  · subst he
    exact .inl ⟨pub "BB", j, rj, hrj, hrec⟩
  · exact .inr ⟨pub "BB", b1, sk, j, j4, m, ⟨rj, hrj, hrec⟩, he, ⟨r4, hr4, hev⟩, hm⟩

end PR4_ShHh

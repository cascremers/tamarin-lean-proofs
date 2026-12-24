/-
  Design document §16 (D70): the lemmas `secretSskD`, `ballotsFromVoters`, `Uniqueness` and
  `EligVerif_DR` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHh.spthy`, proven with Bob DyLean's methodology, without hypotheses.

  Labels as for `secretSskD`: the long-term keys of `X` are corrupt iff `X = 'S'`. The device
  `'D1'` sends its ballot `sg(m, sskD1)` to the voter over the secure channel, where it need not be
  publishable; the voter `'H1'` makes it public in `H_2`, which logs `Send` and `Comm_H_ballot` for
  it. The signature predicate says exactly this: `sg(m, k)` was forwarded by `'H1'`, and `Setup`
  logged `SecretKeyD(k)`, and that `m = encp(v, r, p)` for a vote `v` that `'H1'` sent to the
  device. A publishable ballot under the device key is therefore one the voter forwarded, of
  the voter's vote; `OneSetup` makes the device key unique. The auditor's `A_1` step learns the
  device key from the board (`Setup` posted it) and the tally from the `BB` step (`BB_tal`).
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace aletheaDR_ShHh

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- `m = encp(v, r, p)` for a vote `v` that the voter `'H1'` sent. -/
def voteOf (m : Bytes) (tr : ExecTrace) : Prop :=
  ∃ v r p D j, m = encp(v, r, p) ∧ ActionAt tr j (LAction.user (Action.Send (pub "H1") D v))

theorem voteOf_later {m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : voteOf m tr1) : voteOf m tr2 :=
  let ⟨v, r, p, D, j, hm, hj⟩ := h
  ⟨v, r, p, D, j, hm, actionAt_later hle hj⟩

/-- The voter `'H1'` forwarded the ballot `sg(m, k)` (with `Send` and `Comm_H_ballot`), for a
    device key `k` of `Setup`, and `m` encrypts the voter's vote. -/
def forwarded (m : Bytes) (tr : ExecTrace) : Prop :=
  (∃ k P S j i, ActionAt tr j (LAction.user (Action.Send (pub "H1") P sg(m, k))) ∧
    ActionAt tr j (LAction.user (Action.Comm_H_ballot (pub "H1") S sg(m, k))) ∧
    ActionAt tr i (LAction.user (Action.SecretKeyD k))) ∧ voteOf m tr

theorem forwarded_later {m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : forwarded m tr1) :
    forwarded m tr2 :=
  let ⟨⟨k, P, S, j, i, h1, h2, h3⟩, hv⟩ := h
  ⟨⟨k, P, S, j, i, actionAt_later hle h1, actionAt_later hle h2, actionAt_later hle h3⟩, voteOf_later hle hv⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ m tr := forwarded m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ hle h
    exact forwarded_later (Trace.erase.mono tr1 tr2 hle) h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The label of the long-term keys of `X`: corrupt iff `X` is the server `'S'`. -/
def ltkLabel (X : Bytes) : Label := Label.ofProp (X = pub "S")

/-- A long-term key of `X`. -/
def keyOf (X l : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage Usage.nothing tr

/-- The device key of `Setup`. -/
def devKey (k : Bytes) (tr : ProofTrace) : Prop :=
  keyOf (pub "D1") k tr ∧ ∃ i, ActionAt tr.erase i (LAction.user (Action.SecretKeyD k))

theorem devKey_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : devKey k tr1) : devKey k tr2 :=
  ⟨lift3 hle h.1, let ⟨i, hi⟩ := h.2; ⟨i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩⟩

/-- A message `x` on the secure channel from `A` to `B`: publishable, and sent by the voter with
    `Send(A, B, x)`; or, from the device, a ballot `sg(m, k)` with publishable `m`, a device key
    `k`, and the voter's vote in `m`. -/
def secInv (A B x : Bytes) (tr : ProofTrace) : Prop :=
  (x.Publishable tr ∧ (A = pub "H1" → ∃ j, ActionAt tr.erase j (LAction.user (Action.Send A B x)))) ∨
    (A = pub "D1" ∧ ∃ m k, x = sg(m, k) ∧ m.Publishable tr ∧ devKey k tr ∧ voteOf m tr.erase)

theorem secInv_later {A B x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : secInv A B x tr1) :
    secInv A B x tr2 := by
  have he := Trace.erase.mono tr1 tr2 hle
  rcases h with ⟨h, hs⟩ | ⟨hA, m, k, hx, hm, hk, hv⟩
  · exact .inl ⟨Bytes.Publishable.mono_fast _ _ _ hle h, fun hA => let ⟨j, hj⟩ := hs hA; ⟨j, actionAt_later he hj⟩⟩
  · exact .inr ⟨hA, m, k, hx, Bytes.Publishable.mono_fast _ _ _ hle hm, devKey_later hle hk, voteOf_later he hv⟩

/-- A message `m` on the authentic channel of `A`: publishable; the device key, if it is
    `<'spkD', pk(k)>`; logged by `BB_tal`, if it is a tally of the board. -/
def authInv (A m : Bytes) (tr : ProofTrace) : Prop :=
  m.Publishable tr ∧ (∀ k, m = ⟪pub "spkD", pk(k)⟫ → devKey k tr) ∧
    ∀ v, m = ⟪pub "v", v⟫ → A = pub "BB" → ∃ j, ActionAt tr.erase j (LAction.user (Action.BB_tal A m))

theorem authInv_later {A m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : authInv A m tr1) :
    authInv A m tr2 :=
  ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, fun k hk => devKey_later hle (h.2.1 k hk),
    fun v hv hA => let ⟨j, hj⟩ := h.2.2 v hv hA; ⟨j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_S A B m => secInv A B m tr
    | .Sec A B m => secInv A B m tr
    | .In_S A B m => secInv A B m tr
    | .Out_IR_HP _ _ m => m.Publishable tr
    | .In_IR_HP _ _ m => m.Publishable tr
    | .Out_IR_PS _ _ m => m.Publishable tr
    | .In_IR_PS _ _ m => m.Publishable tr
    | .Out_IR_SP _ _ m => m.Publishable tr
    | .In_IR_SP _ _ m => m.Publishable tr
    | .Out_IR_PH _ _ m => m.Publishable tr
    | .In_IR_PH _ _ m => m.Publishable tr
    | .Out_A A m => authInv A m tr
    | .Auth A m => authInv A m tr
    | .In_A A m => authInv A m tr
    | .Ltk X l => keyOf X l tr
    | .AgSt_H0 H _ => H = pub "H1"
    | .AgSt_H1 H _ => H = pub "H1"
    | .AgSt_D0 D x => D = pub "D1" ∧
        ∀ H S pkS sk, x = ⟪H, S, pkS, sk⟫ → H = pub "H1" ∧ pkS.Publishable tr ∧ devKey sk tr
    | .AgSt_A0 _ x => ∀ S BB pkS, x = ⟪S, BB, pkS⟫ → BB = pub "BB"
    | .AgSt_S0 S x => S = pub "S" ∧
        ∀ sk p, x = ⟪sk, p⟫ → sk.Publishable tr ∧ ∀ k, p = pk(k) → devKey k tr
    | .AgSt_BB0 BB _ => BB = pub "BB" ∧ ∃ i k, ActionAt tr.erase i (LAction.user (Action.SecretKeyD k))
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f
    all_goals first
      | trivial
      | exact secInv_later hle h
      | exact authInv_later hle h
      | exact Bytes.Publishable.mono_fast _ _ _ hle h
      | exact lift3 hle h
      | exact h
      | exact ⟨h.1, fun H S pkS sk hx => let ⟨a, b, c⟩ := h.2 H S pkS sk hx;
          ⟨a, Bytes.Publishable.mono_fast _ _ _ hle b, devKey_later hle c⟩⟩
      | exact ⟨h.1, fun sk p hx => ⟨Bytes.Publishable.mono_fast _ _ _ hle (h.2 sk p hx).1,
          fun k hk => devKey_later hle ((h.2 sk p hx).2 k hk)⟩⟩
      | exact ⟨h.1, let ⟨i, k, hi⟩ := h.2; ⟨i, k, actionAt_later he hi⟩⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .SecretKeyD k => k.Invariant tr ∧ k.label tr = ltkLabel (pub "D1") ∧
        LAction.user (Action.BB_H (pub "BB") ⟪pub "H", pub "H1"⟫) ∈ acts ∧
        LAction.user (Action.CastByCorresp (pub "H1") pk(k)) ∈ acts ∧
        LAction.user (Action.BB_pskDs (pub "BB") ⟪pub "spkD", pk(k)⟫) ∈ acts
    | .Learn_S_ballot _ b => ∃ m k, b = sg(m, k) ∧ forwarded m tr.erase ∧
        ∃ i, ActionAt tr.erase i (LAction.user (Action.SecretKeyD k))
    | .Learn_A_Vs A x => ∀ votes xa ra sk, x = ⟪pub "v", votes⟫ →
        LAction.user (Action.VerifyA2 A (app sig "verzkp"
          [zkp(⟪encp(xa, ra, pk(sk))⟫, ⟪xa⟫, sk),
            ⟪encp(xa, ra, pk(sk))⟫, ⟪xa⟫, pk(sk)])) ∈ acts →
        ∃ b b2 BB H1 h1 A1, ActionAt tr.erase b (LAction.user (Action.BB_tal BB ⟪pub "v", votes⟫)) ∧
          ActionAt tr.erase b2 (LAction.user (Action.BB_H BB ⟪pub "H", H1⟫)) ∧
          ActionAt tr.erase h1 (LAction.user (Action.Send H1 A1 votes))
    | .BB_rec BB x => BB = pub "BB" ∧ x.Publishable tr ∧
        (∃ bp, LAction.user (Action.BB_woS BB ⟪pub "bPrime", bp⟫) ∈ acts) ∧
        ∃ i k, ActionAt tr.erase i (LAction.user (Action.SecretKeyD k))
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := app_free sig_known rfl (by decide)
theorem hsg (m k : Bytes) : sg(m, k) = node "sg" [m, k] := app_free sig_known rfl (by decide)

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- A device key is not publishable. -/
theorem devKey_not_pub {k : Bytes} {tr : ProofTrace} (hk : devKey k tr) (hp : k.Publishable tr) : False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hk.1.2.1] at hc
  exact pub_ne (by decide) hc

/-- With the encryption predicate `False`, a publishable `encp(v, r, p)` has a publishable
    message `v`. -/
theorem encp_msg {tr : ProofTrace} {v r p : Bytes} (h : (node "encp" [v, r, p]).Publishable tr) :
    v.Publishable tr := by
  have hi := h.1
  rw [node_Invariant, shape_role (ρ := .penc) (by decide) (by decide)] at hi
  simp only [roleShape, invExtra] at hi
  have he := hi.2.1
  split at he
  · rcases he.2 with ⟨-, hf⟩ | hp
    · exact hf.elim
    · exact hp
  · exact he

/-! ## The rules keep the invariant -/

theorem chanOutS_ok : RuleInv ChanOut_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_S σ.A σ.B σ.x))) (by simp [ChanOut_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanOut_S]⟩⟩
  intro c hc
  simp only [ChanOut_S, List.mem_singleton] at hc
  subst hc
  exact secInv_later hle h⟩

theorem chanInS_ok : RuleInv ChanIn_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sec σ.A σ.B σ.x))) (by simp [ChanIn_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_S]⟩⟩
  intro c hc
  simp only [ChanIn_S, List.mem_singleton] at hc
  subst hc
  exact secInv_later hle h⟩

theorem chanOutA_ok : RuleInv ChanOut_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_A σ.A σ.x))) (by simp [ChanOut_A])
  simp only [Prem.fact, stateInv_user] at h
  have h : authInv σ.A σ.x tr := h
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

theorem chanoutirhp_ok : RuleInv ChanOut_IR_HP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_HP σ.A σ.B σ.m))) (by simp [ChanOut_IR_HP])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_HP, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_HP], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_HP, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chaninirhp_ok : RuleInv ChanIn_IR_HP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_HP])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_HP, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_HP]⟩⟩
  intro c hc
  simp only [ChanIn_IR_HP, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem chanoutirps_ok : RuleInv ChanOut_IR_PS (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_PS σ.A σ.B σ.m))) (by simp [ChanOut_IR_PS])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_PS, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_PS], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_PS, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chaninirps_ok : RuleInv ChanIn_IR_PS (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_PS])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_PS, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_PS]⟩⟩
  intro c hc
  simp only [ChanIn_IR_PS, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem chanoutirsp_ok : RuleInv ChanOut_IR_SP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_SP σ.A σ.B σ.m))) (by simp [ChanOut_IR_SP])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_SP, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_SP], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_SP, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chaninirsp_ok : RuleInv ChanIn_IR_SP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_SP])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_SP, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_SP]⟩⟩
  intro c hc
  simp only [ChanIn_IR_SP, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem chanoutirph_ok : RuleInv ChanOut_IR_PH (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_PH σ.A σ.B σ.m))) (by simp [ChanOut_IR_PH])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_PH, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_PH], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_PH, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chaninirph_ok : RuleInv ChanIn_IR_PH (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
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
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, fakeEvidence, ActInv.inv], fun _ _ _ _ => ⟨by simp [fakeEvidence], by simp [fakeEvidence]⟩⟩⟩

theorem pki_ok : RuleInv publickeyinfrastructure (fun σ _ => (fun _ => ltkLabel σ.X, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, publickeyinfrastructure, ActInv.inv], fun tr' hle _ _ => ?_⟩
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
    rw [hpk]
    exact pk_publishable h0.1⟩

/-- A tagged message whose tag is not `t` is not `<t, x>`. -/
theorem tag_ne {s t : String} (h : s ≠ t) {x y : Bytes} : ⟪pub s, x⟫ ≠ ⟪pub t, y⟫ :=
  fun e => pub_ne h (tuple_head e)

/-- `authInv` of a publishable message with a tag other than `'spkD'` and `'v'`. -/
theorem authInv_tag {A x : Bytes} {s : String} {tr : ProofTrace} (h1 : s ≠ "spkD") (h2 : s ≠ "v")
    (hp : ⟪pub s, x⟫.Publishable tr) : authInv A ⟪pub s, x⟫ tr :=
  ⟨hp, fun _ hk => absurd hk (tag_ne h1), fun _ hv => absurd hv (tag_ne h2)⟩

theorem setup_ok : RuleInv Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hS := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "S") σ.skS))) (by simp [Setup])
  have hD := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "D1") σ.sskD1))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hS hD
  have hS : keyOf (pub "S") σ.skS tr := hS
  have hD : keyOf (pub "D1") σ.sskD1 tr := hD
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact ⟨hD.1, hD.2.1, by simp [Setup], by simp [Setup], by simp [Setup]⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hskd : ActionAt tr'.erase j (LAction.user (Action.SecretKeyD σ.sskD1)) := hj _ (by simp [Setup])
  have hS' := lift3 hle hS
  have hD' := lift3 hle hD
  have hdev : devKey σ.sskD1 tr' := ⟨hD', j, hskd⟩
  have hskS : σ.skS.Publishable tr' := ⟨hS'.1, by rw [hS'.2.1]; exact fun _ _ _ => rfl⟩
  have hpkS : pk(σ.skS).Publishable tr' := by rw [hpk]; exact pk_publishable hS'.1
  have hpkD : pk(σ.sskD1).Publishable tr' := by rw [hpk]; exact pk_publishable hD'.1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rfl
    · refine ⟨rfl, fun H S pkS sk hx => ?_⟩
      obtain ⟨rfl, -, rfl, rfl⟩ := tuple4_inj hx
      exact ⟨rfl, hpkS, hdev⟩
    · intro S BB pkS hx
      have := tuple_inj sig_known rfl (by simp) hx
      simp only [List.cons.injEq, and_true] at this
      exact this.2.1.symm
    · trivial
    · trivial
    · exact ⟨rfl, j, σ.sskD1, hskd⟩
    · refine ⟨tuple_pub (by simp) (by simp [pub_publishable, hpkD]), fun k hk => ?_,
        fun _ hv => absurd hv (tag_ne (by decide))⟩
      have := tuple_inj sig_known rfl (by simp) hk
      simp only [List.cons.injEq, and_true, true_and] at this
      rw [hpk, hpk] at this
      have := (node_inj this).2
      simp only [List.cons.injEq, and_true] at this
      rw [← this]
      exact hdev
    · exact authInv_tag (by decide) (by decide) (tuple_pub (by simp) (by simp [pub_publishable, hpkS]))
    · exact authInv_tag (by decide) (by decide) (tuple_pub (by simp) (by simp [pub_publishable]))
    · refine ⟨rfl, fun sk p hx => ?_⟩
      have := tuple_inj sig_known rfl (by simp) hx
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl⟩ := this
      refine ⟨hskS, fun k hk => ?_⟩
      rw [hpk, hpk] at hk
      have := (node_inj hk).2
      simp only [List.cons.injEq, and_true] at this
      rw [← this]
      exact hdev
  · intro o ho
    simp [Setup] at ho⟩

theorem h1_ok : RuleInv H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.AgSt_H0 σ.H ⟪σ.D, σ.P, σ.BB, σ.v⟫))) (by simp [H_1])
  simp only [Prem.fact, stateInv_user] at h
  have hH : σ.H = pub "H1" := h
  refine ⟨by simp [eventInv_mkInstance, H_1, ActInv.inv], fun tr' _ _ hlog => ⟨?_, by simp [H_1]⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro c hc
  simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hH
  · exact Or.inl ⟨isPub_publishable hwf.2.2.2.2 tr', fun _ => ⟨j, hj _ (by simp [H_1])⟩⟩⟩

theorem d1_ok : RuleInv D_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫))) (by simp [D_1])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.H σ.D σ.v))) (by simp [D_1])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : σ.D = pub "D1" ∧ ∀ H S pkS sk, ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫ = ⟪H, S, pkS, sk⟫ →
      H = pub "H1" ∧ pkS.Publishable tr ∧ devKey sk tr := h1
  have h2 : secInv σ.H σ.D σ.v tr := h2
  obtain ⟨hD, h1⟩ := h1
  obtain ⟨hH, hpkS, hdev⟩ := h1 σ.H σ.S σ.pkS σ.sskD rfl
  obtain ⟨hv, j, hsend⟩ : σ.v.Publishable tr ∧ ∃ j, ActionAt tr.erase j (LAction.user (Action.Send σ.H σ.D σ.v)) := by
    rcases h2 with ⟨h2, hs⟩ | ⟨hA, -⟩
    · exact ⟨h2, hs hH⟩
    · exact absurd (hH.symm.trans hA) (pub_ne (by decide))
  rw [hH] at hsend
  refine ⟨by simp [eventInv_mkInstance, D_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [D_1]⟩⟩
  have hr := lift3 hle (hfr 0 (by decide))
  intro c hc
  simp only [D_1, List.mem_singleton] at hc
  subst hc
  refine Or.inr ⟨hD, _, σ.sskD, rfl, ?_, devKey_later hle hdev,
    ⟨σ.v, _, σ.pkS, σ.D, j, rfl, actionAt_later (Trace.erase.mono _ _ hle) hsend⟩⟩
  rw [app_free sig_known rfl (by decide)]
  refine node_publishable ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨Bytes.Publishable.mono_fast _ _ _ hle hv, pub_label hr.1 hr.2.1,
    Bytes.Publishable.mono_fast _ _ _ hle hpkS⟩⟩

theorem h2_ok : RuleInv H_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_H1 σ.H ⟪σ.D, σ.P, σ.BB, σ.v⟫))) (by simp [H_2])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.D σ.H σ.b))) (by simp [H_2])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have hH : σ.H = pub "H1" := h1
  have h2 : secInv σ.D σ.H σ.b tr := h2
  refine ⟨by simp [eventInv_mkInstance, H_2, ActInv.inv], fun tr' hle _ hlog => ⟨?_, by simp [H_2]⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro c hc
  simp only [H_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · show σ.b.Publishable tr'
    rcases h2 with ⟨h2, -⟩ | ⟨-, m, k, hb, hm, hk, hvote⟩
    · exact Bytes.Publishable.mono_fast _ _ _ hle h2
    · have hk' := devKey_later hle hk
      have hs : ActionAt tr'.erase j (LAction.user (Action.Send σ.H σ.P σ.b)) := hj _ (by simp [H_2])
      have hc : ActionAt tr'.erase j (LAction.user (Action.Comm_H_ballot σ.H σ.S σ.b)) := hj _ (by simp [H_2])
      rw [hH, hb] at hs hc
      obtain ⟨i, hi⟩ := hk'.2
      rw [hb, hsg]
      exact recSig_publishable (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle hm) hk'.1.1
        (Or.inl ⟨⟨k, σ.P, σ.S, j, i, hs, hc, hi⟩, voteOf_later (Trace.erase.mono _ _ hle) hvote⟩)⟩

theorem h3_ok : RuleInv H_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, H_3, ActInv.inv], fun _ _ _ _ => ⟨?_, by simp [H_3]⟩⟩
  intro c hc
  simp only [H_3, List.mem_singleton] at hc
  subst hc
  trivial⟩

theorem p_ok : RuleInv P (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_IR_HP σ.H σ.P σ.b))) (by simp [P])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, P, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [P]⟩⟩
  intro c hc
  simp only [P, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem p2_ok : RuleInv P_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_IR_SP σ.S σ.P σ.c))) (by simp [P_2])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, P_2, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [P_2]⟩⟩
  intro c hc
  simp only [P_2, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem s1a_ok : RuleInv S_1a (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S ⟪σ.skS, pk(σ.sskDa)⟫))) (by simp [S_1a])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_IR_PS σ.P σ.S
    sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa)))) (by simp [S_1a])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : σ.S = pub "S" ∧ ∀ sk p, ⟪σ.skS, pk(σ.sskDa)⟫ = ⟪sk, p⟫ →
      sk.Publishable tr ∧ ∀ k, p = pk(k) → devKey k tr := h1
  obtain ⟨hS, h1⟩ := h1
  obtain ⟨hsk, hk⟩ := h1 σ.skS _ rfl
  have hdev := hk σ.sskDa rfl
  have hfw : forwarded encp(σ.va, σ.ra, pk(σ.skS)) tr.erase := by
    have h2' : sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa).Publishable tr := h2
    rw [hsg] at h2'
    rcases (recSig_inv (by decide) (by decide) h2').2 with h | h
    · exact h
    · exact (devKey_not_pub hdev h).elim
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [S_1a]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals try trivial
    exact ⟨_, σ.sskDa, rfl, hfw, hdev.2⟩
  have hsk' := Bytes.Publishable.mono_fast _ _ _ hle hsk
  have hb := Bytes.Publishable.mono_fast _ _ _ hle h2
  have he : encp(σ.va, σ.ra, pk(σ.skS)).Publishable tr' := by
    have hb' : sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa).Publishable tr' := hb
    rw [hsg] at hb'
    exact (recSig_inv (by decide) (by decide) hb').1
  have hva : σ.va.Publishable tr' := by
    have he' := he
    rw [app_free sig_known rfl (by decide)] at he'
    exact encp_msg he'
  have hz : zkp(⟪encp(σ.va, σ.ra, pk(σ.skS))⟫, ⟪σ.va⟫,
      σ.skS).Publishable tr' := by
    rw [app_free sig_known rfl (by decide)]
    refine node_publishable ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨tuple_pub (by simp) (by simp [he]), tuple_pub (by simp) (by simp [hva]), hsk'⟩
  intro c hc
  simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · show sg(sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa), σ.skS).Publishable tr'
    rw [hsg (app sig "sg" _) σ.skS]
    exact recSig_publishable (by decide) (by decide) hb hsk'.1 (.inr hsk')
  · exact authInv_tag (by decide) (by decide) (tuple_pub (by simp) (by simp [pub_publishable, hb]))
  · exact authInv_tag (by decide) (by decide) (tuple_pub (by simp) (by simp [pub_publishable, he]))
  · exact ⟨tuple_pub (by simp) (by simp [pub_publishable, hva]), fun _ hk => absurd hk (tag_ne (by decide)),
      fun _ _ hA => absurd (hS.symm.trans hA) (pub_ne (by decide))⟩
  · exact authInv_tag (by decide) (by decide) (tuple_pub (by simp) (by simp [pub_publishable, hz]))⟩

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_BB0 σ.BB ⟪σ.S, σ.spkDa, σ.pkS, σ.Ha⟫))) (by simp [BB])
  have h1 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "b", σ.ba⟫))) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "bPrime", σ.bPrimea⟫))) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "v", σ.va⟫))) (by simp [BB])
  have h4 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "zkp", σ.p⟫))) (by simp [BB])
  simp only [Prem.fact, stateInv_user] at h0 h1 h2 h3 h4
  have g1 : ⟪pub "b", σ.ba⟫.Publishable tr := h1.1
  have g2 : ⟪pub "bPrime", σ.bPrimea⟫.Publishable tr := h2.1
  have g3 : ⟪pub "v", σ.va⟫.Publishable tr := h3.1
  have g4 : ⟪pub "zkp", σ.p⟫.Publishable tr := h4.1
  have h0 : σ.BB = pub "BB" ∧ ∃ i k, ActionAt tr.erase i (LAction.user (Action.SecretKeyD k)) := h0
  obtain ⟨hBB, i, k, hi⟩ := h0
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [BB]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    exact ⟨hBB, g1, ⟨σ.bPrimea, by simp [BB]⟩, i, k, hi⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro c hc
  simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g1)
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g2)
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle g3, fun _ hk => absurd hk (tag_ne (by decide)),
      fun _ _ _ => ⟨j, hj _ (by simp [BB])⟩⟩
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g4)⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ hinv _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_A0 σ.A ⟪σ.S, σ.BB, σ.pkS⟫))) (by simp [A_1])
  have hb := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB
    ⟪pub "b", sg(σ.bPrimea, σ.sskDa)⟫))) (by simp [A_1])
  have hv := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB ⟪pub "v", σ.va⟫))) (by simp [A_1])
  have hk := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB
    ⟪pub "spkD", pk(σ.sskDa)⟫))) (by simp [A_1])
  simp only [Prem.fact, stateInv_user] at h0 hb hv hk
  have h0 : ∀ S BB pkS, ⟪σ.S, σ.BB, σ.pkS⟫ = ⟪S, BB, pkS⟫ → BB = pub "BB" := h0
  have hb : authInv σ.BB ⟪pub "b", sg(σ.bPrimea, σ.sskDa)⟫ tr := hb
  have hv : authInv σ.BB ⟪pub "v", σ.va⟫ tr := hv
  have hk : authInv σ.BB ⟪pub "spkD", pk(σ.sskDa)⟫ tr := hk
  have hBB := h0 _ _ _ rfl
  have hdev := hk.2.1 σ.sskDa rfl
  obtain ⟨jt, htal⟩ := hv.2.2 σ.va rfl hBB
  have hsig : sg(σ.bPrimea, σ.sskDa).Publishable tr :=
    tuple_args_publishable sig_known rfl hb.1 (by simp) _ (by simp)
  rw [hsg] at hsig
  have hfw : forwarded σ.bPrimea tr.erase := by
    rcases (recSig_inv (by decide) (by decide) hsig).2 with h | h
    · exact h
    · exact (devKey_not_pub hdev h).elim
  obtain ⟨-, v, r, p, D, jv, hm, hsend⟩ := hfw
  obtain ⟨i0, hi0⟩ := hdev.2
  obtain ⟨ri0, hri0, -, -, -, hbbh, -, -⟩ := act_inv hinv hi0
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [A_1], by simp [A_1]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  intro votes xa ra sk hx hver
  have hvotes : σ.va = votes := by
    have := tuple_inj sig_known rfl (by simp) hx
    simpa using this
  have hvz : ∀ xs : List Bytes, app sig "verzkp" xs = node "verzkp" xs := fun _ => app_free sig_known rfl (by decide)
  have hver' : verzkp(zkp(⟪encp(xa, ra, pk(sk))⟫,
        ⟪xa⟫, sk), ⟪encp(xa, ra, pk(sk))⟫, ⟪xa⟫,
        pk(sk)) = verzkp(σ.p, ⟪σ.bPrimea⟫, ⟪σ.va⟫, σ.pkS) := by
    simpa [A_1] using hver
  rw [hvz, hvz] at hver'
  have hargs := (node_inj hver').2
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨-, hbp, hva, -⟩ := hargs
  simp only [tuple] at hbp hva
  rw [hm, app_free sig_known rfl (by decide), app_free sig_known rfl (by decide)] at hbp
  have hxv : xa = v := by
    have := (node_inj hbp).2
    simp only [List.cons.injEq] at this
    exact this.1
  subst hvotes
  refine ⟨jt, i0, σ.BB, pub "H1", jv, D, htal, ?_, ?_⟩
  · rw [hBB]
    exact ⟨ri0, hri0, hbbh⟩
  · rw [← hva, hxv]
    exact hsend⟩

theorem h4_ok : RuleInv H_4 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, H_4, ActInv.inv], fun _ _ _ _ => ⟨by simp [H_4], by simp [H_4]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOutS_ok⟩
  · exact ⟨_, chanInS_ok⟩
  · exact ⟨_, chanOutA_ok⟩
  · exact ⟨_, chanInA_ok⟩
  · exact ⟨_, chanoutirhp_ok⟩
  · exact ⟨_, chaninirhp_ok⟩
  · exact ⟨_, chanoutirps_ok⟩
  · exact ⟨_, chaninirps_ok⟩
  · exact ⟨_, chanoutirsp_ok⟩
  · exact ⟨_, chaninirsp_ok⟩
  · exact ⟨_, chanoutirph_ok⟩
  · exact ⟨_, chaninirph_ok⟩
  · exact ⟨_, fakeEvidence_ok⟩
  · exact ⟨_, pki_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, h1_ok⟩
  · exact ⟨_, d1_ok⟩
  · exact ⟨_, h2_ok⟩
  · exact ⟨_, p_ok⟩
  · exact ⟨_, s1a_ok⟩
  · exact ⟨_, p2_ok⟩
  · exact ⟨_, h3_ok⟩
  · exact ⟨_, bb_ok⟩
  · exact ⟨_, a1_ok⟩
  · exact ⟨_, h4_ok⟩

/-! ## The lemmas -/

section

variable {es : List (Entry Fact Action)}

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- `SecretKeyD(k)` is logged by `Setup`, for its device key. -/
theorem skd_setup (hes : ReachableE rules es) {a : Nat} {k : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.SecretKeyD k))) :
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat),
      StepAt rules es pre Setup σ hs ∧ a = pre.length + Setup.nFresh ∧ k = σ.sskD1 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, ChanOut_IR_HP, ChanIn_IR_HP, ChanOut_IR_PS, ChanIn_IR_PS, ChanOut_IR_SP, ChanIn_IR_SP, ChanOut_IR_PH, ChanIn_IR_PH, fakeEvidence, publickeyinfrastructure, Setup, H_1, D_1, H_2, P, S_1a, P_2, H_3, BB, A_1, H_4] at hact; done)
  simp only [Setup, List.mem_cons, Action.SecretKeyD.injEq, reduceCtorEq, false_or, List.not_mem_nil,
    or_false] at hact
  exact ⟨pre, σ, hs, hstep, rfl, hact⟩

end

/-- **One device key** (`OneSetup`). -/
theorem skd_unique {tr : ExecTrace} (h : tr.Reachable transition) (hos : OneSetup tr) {a b : Nat}
    {k k' : Bytes} (ha : ActionAt tr a (LAction.user (Action.SecretKeyD k)))
    (hb : ActionAt tr b (LAction.user (Action.SecretKeyD k'))) : k = k' := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, σ, hs, hst, rfl, rfl⟩ := skd_setup hes ha
  obtain ⟨p', σ', hs', hst', rfl, rfl⟩ := skd_setup hes hb
  have e1 := act_of_step hst (a := Action.Setup) (by simp [Setup])
  have e2 := act_of_step hst' (a := Action.Setup) (by simp [Setup])
  have hl := hos _ _ ⟨e1, e2⟩
  have h1 := hst.event
  have h2 := hst'.event
  rw [← hl, h1] at h2
  simp only [Option.some.injEq, Entry.ev.injEq] at h2
  have hm : LAction.user (Action.SecretKeyD σ.sskD1) ∈ (Setup.instAt σ' hs' p'.length).actions := by
    rw [← h2]; simp [Rule.instAt, mkInstance, Setup]
  simpa [Rule.instAt, mkInstance, Setup] using hm

/-- **`secretSskD`**, proven with Bob DyLean's methodology: a known device key has a corrupt
    label, `ltkLabel 'D1'`, so `'D1' = 'S'`. -/
theorem secretSskD_proof : secretSskD := by
  intro tr h _ _ sskD i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, -, -, hki, hkl, -⟩ := act_inv hinv hi
  obtain ⟨hkj, hc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkj),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
  exact pub_ne (by decide) hc

/-- **`ballotsFromVoters`**, proven with Bob DyLean's methodology: the server's ballot is
    publishable and signed with the device key, so the voter forwarded it. -/
theorem ballotsFromVoters_proof : ballotsFromVoters := by
  intro tr h _ hres S b i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, -, -, m, k, rfl, hfw, i', hk⟩ := act_inv hinv hi
  obtain ⟨⟨k', P, S', j, i'', -, hc, hk'⟩, -⟩ := hfw
  rw [Trace.erase_prefix] at hk hc hk'
  obtain rfl := skd_unique h hres.2.2.2.2.1 (actionAt_prefix hk).2 (actionAt_prefix hk').2
  exact ⟨pub "H1", S', j, (actionAt_prefix hc).2⟩

/-- **`Uniqueness`**, proven with Bob DyLean's methodology: without the `Faulty` disjuncts, the
    posted ballot is signed with the device key (`BB_pskDs` of `Setup`), and it is publishable, so
    the voter `'H1'` forwarded it (`Send`); `Setup` logs `BB_H` and `CastByCorresp`. -/
theorem Uniqueness_proof : Uniqueness := by
  rintro tr h - hres i bs BB ⟨-, hnf, hrec⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, -, hBB, hpub, ⟨bp, hwoS⟩, i0, k, hk⟩ := act_inv hinv hrec
  subst hBB
  rw [Trace.erase_prefix] at hk
  have hk := (actionAt_prefix hk).2
  obtain ⟨rk, hrk, -, hki, hkl, hbbh, hcast, hpsk⟩ := act_inv hinv hk
  have hbs : bs = sg(bp, k) := by
    by_cases hne : bs = sg(bp, k)
    · exact hne
    · exact (hnf ⟨pub "BB", bs, bp, k, i, i, i0, hrec, ⟨ri, hri, hwoS⟩, ⟨rk, hrk, hpsk⟩, hne⟩).elim
  have hbsp : bs.Publishable (trP.prefix i) := tuple_args_publishable sig_known rfl hpub (by simp) bs (by simp)
  rw [hbs, hsg] at hbsp
  obtain ⟨-, hsig⟩ := recSig_inv (by decide) (by decide) hbsp
  rcases hsig with hfw | hp
  · obtain ⟨⟨k', P, S, j, i', hs, -, hk'⟩, -⟩ := hfw
    rw [Trace.erase_prefix] at hs hk'
    obtain rfl := skd_unique h hres.2.2.2.2.1 hk (actionAt_prefix hk').2
    refine ⟨pub "BB", pub "H1", bp, k, i0, i0, j, P, ⟨rk, hrk, hbbh⟩, hbs, ⟨rk, hrk, hcast⟩, ?_⟩
    rw [hbs]
    exact (actionAt_prefix hs).2
  · exfalso
    have hc := corrupt_of_canFlow hp.2
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hp.1),
      ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
    exact pub_ne (by decide) hc

/-- **`EligVerif_DR`**, proven with Bob DyLean's methodology: the auditor's step checked the
    zero-knowledge proof for the posted ballot `sg(encp(xa, ra, pk(sk)), sskDa)` under the device key
    from the board; the ballot is publishable, so the voter forwarded it, and it encrypts the
    voter's vote `xa`, which the `BB` step tallied. -/
theorem EligVerif_DR_proof : EligVerif_DR := by
  intro tr h _ _ A a votes sk xa ra ⟨hv, hver⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, -, hinvA⟩ := act_inv hinv hv
  obtain ⟨ri', hri', hmem'⟩ := hver
  obtain rfl := eventLoggedAt_unique hri hri'
  obtain ⟨b, b2, BB, H1, h1, A1, e1, e2, e3⟩ := hinvA votes xa ra sk rfl hmem'
  rw [Trace.erase_prefix] at e1 e2 e3
  exact ⟨b, b2, BB, H1, h1, A1, (actionAt_prefix e1).2, (actionAt_prefix e2).2, (actionAt_prefix e3).2⟩

end aletheaDR_ShHh


/-
  Design document §16 (D70): the lemma `DRauth` of
  `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHh.spthy`, proven with
  Bob DyLean's methodology, without hypotheses, as for `aletheaDR_ShHm` (the honest voter's rules
  forward public values; its evidence `c` arrives on a public channel).

  The server's long-term key is secret (the label of `X`'s keys is corrupt iff `X ≠ 'S'`); its
  zero-knowledge proof `zkp(…, ~skS)` is declared a key derivation (`#tamarin_proof_traces roles`):
  `zkp` has no equations, so the attacker learns nothing from it, and its label is public. The
  signature predicate of `X`'s key: `X` logged `Learn_S_ballot(X, m)` for the signed `m`. The
  authentic channel from `'S'` carries the ballot of a `Learn_S_ballot('S', ·)` (tag `'b'`) and
  the message of a ballot signed with the device key of `Setup` (tag `'bPrime'`). `S_1a` runs once
  (`onlyonce8`), and `Setup` once (`OneSetup`), so the evidence's ballot, the board's ballot and its
  message are those of the one ballot.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.Theory
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHh.ThAletheaDRShHhProofs
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace aletheaDR_ShHh

#tamarin_proof_traces roles [("zkp", Tamarin.Role.kdf)]

/-- The usage of the long-term keys of `X`, which names `X`. -/
def ltkUsage (X : Bytes) : Usage := { type := "DRLtk", tag := "", data := some X }

theorem ltkUsage_inj {X Y : Bytes} (h : ltkUsage X = ltkUsage Y) : X = Y := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := ∀ X, u = ltkUsage X → ∃ i, ActionAt tr.erase i (LAction.user (Action.Learn_S_ballot X m))
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ _ := Label.pub

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h X hX
    obtain ⟨i, hi⟩ := h X hX
    exact ⟨i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The label of the long-term keys of `X`: corrupt iff `X` is not the server `'S'`. -/
def ltkLabel (X : Bytes) : Label := Label.ofProp (X ≠ pub "S")

/-- A long-term key of `X`. -/
def keyOf (X l : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr

/-- The server logged `Learn_S_ballot('S', b)`. -/
def ballotAt (b : Bytes) (trL : ExecTrace) : Prop :=
  ∃ i, ActionAt trL i (LAction.user (Action.Learn_S_ballot (pub "S") b))

/-- `Setup` published `pk(sk)` as the device's key. -/
def dkeyAt (sk : Bytes) (trL : ExecTrace) : Prop :=
  ∃ j, ActionAt trL j (LAction.user (Action.BB_pskDs (pub "BB") ⟪pub "spkD", pk(sk)⟫))

theorem ballotAt_later {b : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : ballotAt b tr1) : ballotAt b tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

theorem dkeyAt_later {sk : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : dkeyAt sk tr1) : dkeyAt sk tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

/-- What the authentic channel from `A` carries: from `'S'`, its ballot (tag `'b'`) and the
    message of its ballot, signed with `Setup`'s device key (tag `'bPrime'`). -/
def authOk (A m : Bytes) (trL : ExecTrace) : Prop :=
  A = pub "S" →
    (∀ y, m = ⟪pub "b", y⟫ → ballotAt y trL) ∧
    (∀ y, m = ⟪pub "bPrime", y⟫ → ∃ sk, ballotAt sg(y, sk) trL ∧ dkeyAt sk trL)

theorem authOk_later {A m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : authOk A m tr1) : authOk A m tr2 :=
  fun hA => ⟨fun y hy => ballotAt_later hle ((h hA).1 y hy),
    fun y hy => let ⟨sk, h1, h2⟩ := (h hA).2 y hy; ⟨sk, ballotAt_later hle h1, dkeyAt_later hle h2⟩⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_S _ _ m => m.Publishable tr
    | .Sec _ _ m => m.Publishable tr
    | .In_S _ _ m => m.Publishable tr
    | .Out_IR_HP _ _ m => m.Publishable tr
    | .In_IR_HP _ _ m => m.Publishable tr
    | .Out_IR_PS _ _ m => m.Publishable tr
    | .In_IR_PS _ _ m => m.Publishable tr
    | .Out_IR_SP _ _ m => m.Publishable tr
    | .In_IR_SP _ _ m => m.Publishable tr
    | .Out_IR_PH _ _ m => m.Publishable tr
    | .In_IR_PH _ _ m => m.Publishable tr
    | .Out_A A m => m.Publishable tr ∧ authOk A m tr.erase
    | .Auth A m => m.Publishable tr ∧ authOk A m tr.erase
    | .In_A A m => m.Publishable tr ∧ authOk A m tr.erase
    | .Ltk X l => keyOf X l tr
    | .AgSt_D0 _ x => ∀ H S pkS sk, x = ⟪H, S, pkS, sk⟫ → pkS.Publishable tr ∧ sk.Publishable tr
    | .AgSt_S0 S x => ∀ sk p, x = ⟪sk, p⟫ → keyOf S sk tr ∧
        ∃ j, ActionAt tr.erase j (LAction.user (Action.BB_pskDs (pub "BB") ⟪pub "spkD", p⟫))
    | .AgSt_BB0 B x => B = pub "BB" ∧ ∀ S a b c, x = ⟪S, a, b, c⟫ → S = pub "S"
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f
    all_goals first
      | trivial
      | exact Bytes.Publishable.mono_fast _ _ _ hle h
      | exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, authOk_later he h.2⟩
      | exact lift3 hle h
      | exact fun H S pkS sk hx => (h H S pkS sk hx).imp (Bytes.Publishable.mono_fast _ _ _ hle)
          (Bytes.Publishable.mono_fast _ _ _ hle)
      | exact fun sk p hx => let ⟨h1, j, hj⟩ := h sk p hx; ⟨lift3 hle h1, j, actionAt_later he hj⟩
      | exact h

/-- The evidence is known; the board's server key is `'S'`'s; the board's device key and the
    server's ballot are unique in their rule instance; the board's ballot and its message come
    from the server. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Evidence _ e => e.Publishable tr
    | .BB_pkS _ x => ∀ k, x = ⟪pub "spkS", pk(k)⟫ → keyOf (pub "S") k tr
    | .BB_pskDs _ x => LAction.user Action.Setup ∈ acts ∧
        ∀ B' x', LAction.user (Action.BB_pskDs B' x') ∈ acts → x' = x
    | .Learn_S_ballot _ b => LAction.user Action.S1 ∈ acts ∧
        ∀ S' b', LAction.user (Action.Learn_S_ballot S' b') ∈ acts → b' = b
    | .BB_rec _ x => ∀ y, x = ⟪pub "b", y⟫ → ballotAt y tr.erase
    | .BB_woS _ x => ∀ y, x = ⟪pub "bPrime", y⟫ → ∃ sk, ballotAt sg(y, sk) tr.erase ∧
        dkeyAt sk tr.erase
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

/-- A zero-knowledge proof is publishable: its label is public. -/
theorem zkp_publishable {args : List Bytes} {tr : ProofTrace} (h : ∀ a ∈ args, a.Invariant tr) :
    (node "zkp" args).Publishable tr :=
  ⟨(node_Invariant_kdf (by decide) (by decide) args tr).2 h, by
    rw [node_label_kdf (by decide) (by decide)]
    intro _ _ _
    rw [Label.isCorrupt_join]
    exact .inl trivial⟩

/-- A key of `X ≠ 'S'` is publishable. -/
theorem key_pub {X l : Bytes} {tr : ProofTrace} (h : keyOf X l tr) (hX : X ≠ pub "S") : l.Publishable tr :=
  ⟨h.1, by rw [h.2.1]; exact fun _ _ _ => hX⟩

/-- A key of `'S'` is not publishable. -/
theorem key_not_pub {l : Bytes} {tr : ProofTrace} (h : keyOf (pub "S") l tr) (hp : l.Publishable tr) : False := by
  have hc := corrupt_of_canFlow hp.2
  rw [h.2.1] at hc
  exact hc rfl

/-- A key of `'S'` has the usage `ltkUsage 'S'`. -/
theorem key_usage {l : Bytes} {tr : ProofTrace} (h : keyOf (pub "S") l tr) : l.usage tr = ltkUsage (pub "S") := by
  rcases h.2.2 with hu | hu
  · exact hu
  · exact (key_not_pub h ⟨h.1, hu⟩).elim

/-- Two tagged pairs with different tags differ. -/
theorem tag_ne {s t : String} {y z : Bytes} (hst : s ≠ t) (h : ⟪pub s, y⟫ = ⟪pub t, z⟫) : False := by
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  exact pub_ne hst this.1

theorem tag_snd {s : String} {y z : Bytes} (h : ⟪pub s, y⟫ = ⟪pub s, z⟫) : y = z := by
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  exact this.2

/-- A message on the authentic channel of an agent other than `'S'`. -/
theorem authOk_other {A m : Bytes} {trL : ExecTrace} (hA : A ≠ pub "S") : authOk A m trL :=
  fun h => (hA h).elim

/-- A tagged message other than `'b'` and `'bPrime'` on the authentic channel. -/
theorem authOk_tag {A y : Bytes} {s : String} {trL : ExecTrace} (h1 : s ≠ "b") (h2 : s ≠ "bPrime") :
    authOk A ⟪pub s, y⟫ trL :=
  fun _ => ⟨fun _ hy => (tag_ne h1 hy).elim, fun _ hy => (tag_ne h2 hy).elim⟩

/-! ## The rules keep the invariant -/

theorem chanOutS_ok : RuleInv ChanOut_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_S σ.A σ.B σ.x))) (by simp [ChanOut_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanOut_S]⟩⟩
  intro c hc
  simp only [ChanOut_S, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem chanInS_ok : RuleInv ChanIn_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sec σ.A σ.B σ.x))) (by simp [ChanIn_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_S]⟩⟩
  intro c hc
  simp only [ChanIn_S, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem chanOutA_ok : RuleInv ChanOut_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_A σ.A σ.x))) (by simp [ChanOut_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_A, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h' := Bytes.Publishable.mono_fast _ _ _ hle h.1
  have ha := authOk_later (Trace.erase.mono tr tr' hle) h.2
  refine ⟨fun c hc => by simp only [ChanOut_A, List.mem_singleton] at hc; subst hc; exact ⟨h', ha⟩, ?_⟩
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
  exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, authOk_later (Trace.erase.mono tr tr' hle) h.2⟩⟩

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

theorem pki_ok : RuleInv publickeyinfrastructure (fun σ _ => (fun _ => ltkLabel σ.X, ltkUsage σ.X)) := ⟨by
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

theorem setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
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
    · trivial
    · exact ⟨by simp [Setup], fun B' x' h => by simp [Setup] at h; exact h.2⟩
    · intro k hk
      have := tag_snd hk
      rw [hpk, hpk] at this
      obtain rfl : σ.skS = k := by have := (node_inj this).2; simpa using this
      exact hS
    all_goals trivial
  have hS' := lift3 hle hS
  have hD' := lift3 hle hD
  have hskD : σ.sskD1.Publishable tr' := key_pub hD' (pub_ne (by decide))
  have hpkS : pk(σ.skS).Publishable tr' := by rw [hpk]; exact pk_publishable hS'.1
  have hpkD : pk(σ.sskD1).Publishable tr' := by rw [hpk]; exact pk_publishable hD'.1
  have hBB : pub "BB" ≠ pub "S" := pub_ne (by decide)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · intro H S pkS sk hx
      obtain ⟨-, -, rfl, rfl⟩ := tuple4_inj hx
      exact ⟨hpkS, hskD⟩
    · trivial
    · trivial
    · trivial
    · refine ⟨rfl, fun S a b c hx => ?_⟩
      obtain ⟨rfl, -, -, -⟩ := tuple4_inj hx
      rfl
    · exact ⟨tuple_pub (by simp) (by simp [pub_publishable, hpkD]), authOk_other hBB⟩
    · exact ⟨tuple_pub (by simp) (by simp [pub_publishable, hpkS]), authOk_other hBB⟩
    · exact ⟨tuple_pub (by simp) (by simp [pub_publishable]), authOk_other hBB⟩
    · intro sk p hx
      have := tuple_inj sig_known rfl (by simp) hx
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨hS', tr.length, actionAt_of_loggedAt hlog (by simp [Setup])⟩
  · intro o ho
    simp [Setup] at ho⟩

theorem d1_ok : RuleInv D_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫))) (by simp [D_1])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.H σ.D σ.v))) (by simp [D_1])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hpkS, hsk⟩ := h1 σ.H σ.S σ.pkS σ.sskD rfl
  refine ⟨by simp [eventInv_mkInstance, D_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [D_1]⟩⟩
  have hr := lift3 hle (hfr 0 (by decide))
  have hsk' := Bytes.Publishable.mono_fast _ _ _ hle hsk
  intro c hc
  simp only [D_1, List.mem_singleton] at hc
  subst hc
  show sg(encp(σ.v, fr[0], σ.pkS), σ.sskD).Publishable tr'
  rw [hsg, app_free sig_known rfl (by decide)]
  refine recSig_publishable (by decide) (by decide) ?_ hsk'.1 (.inr hsk')
  refine node_publishable ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h2, pub_label hr.1 hr.2.1,
    Bytes.Publishable.mono_fast _ _ _ hle hpkS⟩⟩

theorem h1_ok : RuleInv H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, H_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [H_1]⟩⟩
  intro c hc
  simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact isPub_publishable hwf.2.2.2.2 tr'⟩

theorem h2_ok : RuleInv H_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_S σ.D σ.H σ.b))) (by simp [H_2])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, H_2, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [H_2]⟩⟩
  intro c hc
  simp only [H_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem h3_ok : RuleInv H_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_IR_PH σ.P σ.H σ.c))) (by simp [H_3])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [H_3]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [H_3, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · exact h
    · trivial
  · intro c hc
    simp only [H_3, List.mem_singleton] at hc
    subst hc
    trivial⟩

theorem h4_ok : RuleInv H_4 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, H_4, ActInv.inv], fun _ _ _ _ => ⟨by simp [H_4], by simp [H_4]⟩⟩⟩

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

theorem s1a_ok : RuleInvF S_1a (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S ⟪σ.skS, pk(σ.sskDa)⟫))) (by simp [S_1a])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_IR_PS σ.P σ.S
    sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa)))) (by simp [S_1a])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hkey, j, hj⟩ := h1 σ.skS _ rfl
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [S_1a]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨by simp [S_1a], fun S' b' h => by simp [S_1a] at h; exact h.2⟩
    all_goals trivial
  have he := Trace.erase.mono tr tr' hle
  have hk := lift3 hle hkey
  have hb := Bytes.Publishable.mono_fast _ _ _ hle h2
  have hlearn : ActionAt tr'.erase tr.length (LAction.user (Action.Learn_S_ballot σ.S
      sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa))) :=
    actionAt_of_loggedAt hlog (by simp [S_1a])
  have he' : encp(σ.va, σ.ra, pk(σ.skS)).Publishable tr' := by
    have hb' := hb
    rw [hsg] at hb'
    exact (recSig_inv (by decide) (by decide) hb').1
  have hva : σ.va.Publishable tr' := by
    have he'' := he'
    rw [app_free sig_known rfl (by decide)] at he''
    exact encp_msg he''
  have hz : zkp(⟪encp(σ.va, σ.ra, pk(σ.skS))⟫, ⟪σ.va⟫,
      σ.skS).Publishable tr' := by
    rw [app_free sig_known rfl (by decide)]
    refine zkp_publishable ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(tuple_pub (by simp) (by simp [he'])).1, (tuple_pub (by simp) (by simp [hva])).1, hk.1⟩
  have hsp : AppPreds.signPred (σ.skS.usage tr')
      sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa) tr' ∨ σ.skS.Publishable tr' := by
    rcases hk.2.2 with hu | hu
    · refine .inl fun X hX => ?_
      rw [hu] at hX
      obtain rfl := ltkUsage_inj hX
      exact ⟨_, hlearn⟩
    · exact .inr ⟨hk.1, hu⟩
  intro c hc
  simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · show sg(sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa), σ.skS).Publishable tr'
    rw [hsg (app sig "sg" _) σ.skS]
    exact recSig_publishable (by decide) (by decide) hb hk.1 hsp
  · refine ⟨tuple_pub (by simp) (by simp [pub_publishable, hb]), fun hS => ⟨fun y hy => ?_, fun y hy => (tag_ne (by decide) hy).elim⟩⟩
    rw [hS] at hlearn
    rw [← tag_snd hy]
    exact ⟨_, hlearn⟩
  · refine ⟨tuple_pub (by simp) (by simp [pub_publishable, he']), fun hS => ⟨fun y hy => (tag_ne (by decide) hy).elim, fun y hy => ?_⟩⟩
    rw [hS] at hlearn
    rw [← tag_snd hy]
    exact ⟨σ.sskDa, ⟨_, hlearn⟩, j, actionAt_later he hj⟩
  · exact ⟨tuple_pub (by simp) (by simp [pub_publishable, hva]), authOk_tag (by decide) (by decide)⟩
  · exact ⟨tuple_pub (by simp) (by simp [pub_publishable, hz]), authOk_tag (by decide) (by decide)⟩⟩

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_BB0 σ.BB ⟪σ.S, σ.spkDa, σ.pkS, σ.Ha⟫))) (by simp [BB])
  have h1 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "b", σ.ba⟫))) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "bPrime", σ.bPrimea⟫))) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "v", σ.va⟫))) (by simp [BB])
  have h4 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "zkp", σ.p⟫))) (by simp [BB])
  simp only [Prem.fact, stateInv_user] at h0 h1 h2 h3 h4
  obtain ⟨hB, hS⟩ := h0
  have hS := hS _ _ _ _ rfl
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [BB]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · intro y hy
      rw [← tag_snd hy]
      exact (h1.2 hS).1 _ rfl
    · intro y hy
      rw [← tag_snd hy]
      exact (h2.2 hS).2 _ rfl
    all_goals trivial
  have hBB : σ.BB ≠ pub "S" := by rw [hB]; exact pub_ne (by decide)
  intro c hc
  simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h1.1, authOk_other hBB⟩
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h2.1, authOk_other hBB⟩
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h3.1, authOk_other hBB⟩
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h4.1, authOk_other hBB⟩⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, A_1, ActInv.inv], fun _ _ _ _ => ⟨by simp [A_1], by simp [A_1]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOutS_ok.toF⟩
  · exact ⟨_, chanInS_ok.toF⟩
  · exact ⟨_, chanOutA_ok.toF⟩
  · exact ⟨_, chanInA_ok.toF⟩
  · exact ⟨_, chanoutirhp_ok.toF⟩
  · exact ⟨_, chaninirhp_ok.toF⟩
  · exact ⟨_, chanoutirps_ok.toF⟩
  · exact ⟨_, chaninirps_ok.toF⟩
  · exact ⟨_, chanoutirsp_ok.toF⟩
  · exact ⟨_, chaninirsp_ok.toF⟩
  · exact ⟨_, chanoutirph_ok.toF⟩
  · exact ⟨_, chaninirph_ok.toF⟩
  · exact ⟨_, fakeEvidence_ok.toF⟩
  · exact ⟨_, pki_ok.toF⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, h1_ok.toF⟩
  · exact ⟨_, d1_ok.toF⟩
  · exact ⟨_, h2_ok.toF⟩
  · exact ⟨_, p_ok.toF⟩
  · exact ⟨_, s1a_ok⟩
  · exact ⟨_, p2_ok.toF⟩
  · exact ⟨_, h3_ok.toF⟩
  · exact ⟨_, bb_ok.toF⟩
  · exact ⟨_, a1_ok.toF⟩
  · exact ⟨_, h4_ok.toF⟩

/-! ## The lemma -/

/-- The server's ballot is unique: `S_1a` runs once. -/
theorem ballot_unique {trP : ProofTrace} (hinv : trP.Invariant)
    (hS1 : ∀ i j, ActionAt trP.erase i (LAction.user Action.S1) ∧ ActionAt trP.erase j (LAction.user Action.S1) → i = j)
    {b b' : Bytes} (hb : ballotAt b trP.erase) (hb' : ballotAt b' trP.erase) : b = b' := by
  obtain ⟨i, hi⟩ := hb
  obtain ⟨j, hj⟩ := hb'
  obtain ⟨ri, hri, -, hsi, hui⟩ := act_inv hinv hi
  obtain ⟨rj, hrj, hmj, hsj, -⟩ := act_inv hinv hj
  obtain rfl := hS1 i j ⟨⟨ri, hri, hsi⟩, ⟨rj, hrj, hsj⟩⟩
  obtain rfl := eventLoggedAt_unique hri hrj
  exact (hui _ _ hmj).symm

theorem ballotAt_prefix {b : Bytes} {trP : ProofTrace} {k : Nat} (h : ballotAt b (trP.prefix k).erase) :
    ballotAt b trP.erase := by
  rw [Trace.erase_prefix] at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, (actionAt_prefix hi).2⟩

/-- **`DRauth`**, proven with Bob DyLean's methodology: evidence `sg(b, skS)` under the board's
    server key was signed by the server (its key is secret), so `b` is the server's one ballot,
    which the board records; the board's ballot and its message are those of the one ballot, signed
    with the one device key of `Setup`. -/
theorem DRauth_proof : DRauth := by
  intro tr h hlin hres S i _
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  have hS1 : ∀ i j, ActionAt trP.erase i (LAction.user Action.S1) ∧
      ActionAt trP.erase j (LAction.user Action.S1) → i = j :=
    fun i j hij => onlyonce8_proof _ h hlin hres i j hij
  refine ⟨?_, ?_⟩
  · rintro ⟨b, BB, skS, k, l, m, ba, hk, hne, hl, hm⟩
    obtain ⟨_, _, _, hrec⟩ := act_inv hinv hk
    have hba := ballotAt_prefix (hrec ba rfl)
    obtain ⟨_, _, _, hev⟩ := act_inv hinv hl
    obtain ⟨_, _, _, hkey⟩ := act_inv hinv hm
    have hkS := lift3 (Trace.prefix_le trP m) (hkey skS rfl)
    have hs := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le trP l) hev
    rw [hsg] at hs
    rcases (recSig_inv (by decide) (by decide) hs).2 with hp | hp
    · rw [key_usage hkS] at hp
      obtain ⟨j, hj⟩ := hp _ rfl
      exact hne (ballot_unique hinv hS1 ⟨j, hj⟩ hba)
    · exact key_not_pub hkS hp
  · rintro ⟨BB, ba, bPrimea, sskDa, k, l, m, hk, hl, hm, hne⟩
    obtain ⟨_, _, _, hrec⟩ := act_inv hinv hk
    have hba := ballotAt_prefix (hrec ba rfl)
    obtain ⟨_, _, _, hwos⟩ := act_inv hinv hl
    obtain ⟨sk, hsb, j, hj⟩ := hwos bPrimea rfl
    have hsb := ballotAt_prefix hsb
    rw [Trace.erase_prefix] at hj
    obtain ⟨-, hj⟩ := actionAt_prefix hj
    obtain ⟨rm, hrm, -, hsetm, hum⟩ := act_inv hinv hm
    obtain ⟨rj, hrj, hmj, hsetj, -⟩ := act_inv hinv hj
    obtain rfl := hres.2.2.2.2.1 m j ⟨⟨rm, hrm, hsetm⟩, ⟨rj, hrj, hsetj⟩⟩
    obtain rfl := eventLoggedAt_unique hrm hrj
    have hpk' := tag_snd (hum _ _ hmj)
    rw [hpk, hpk] at hpk'
    obtain rfl : sk = sskDa := by have := (node_inj hpk').2; simpa using this
    exact hne (ballot_unique hinv hS1 hba hsb)

end aletheaDR_ShHh

/-
  Design document §16 (D70, D71): the lemmas `secretSskD`, `ballotsFromVoters` and
  `EligVerif_1…8` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_vot_ShHh.spthy`, proven with Bob DyLean's methodology, without hypotheses.

  The device keys are fresh values of `Setup` with the label `secret` and a usage that names their
  voter (`'H1'`, `'H2'`); `Setup` logs `Pseudonym(H, pk(k))`. The signature predicate for a key of
  the voter `H` says that `m = encp(v, r, p)` for a vote `v` that `H` sent (`Send`, logged by
  `H_1` with the secure channel's message, which `D_1` signs). The board posts the device keys
  `pk(k1) + pk(k2)` (`BB_pskDs`) and the tally (`BB_tal`); the auditor's `A_1` step reads them
  over the authentic channel, together with the ballots `sg(bPrimea, sskDa) + sg(bPrimeb, sskDb)`,
  which are publishable and hence of the two different voters. The variants permute the
  arguments of the proof of `VerifyA2`; the votes are then the union in the other order.

  For `ballotsFromVoters`, the device's ballot travels to the voter over the secure channel
  without being publishable; the voter's `H_2` step makes it public and logs `Comm_H_ballot`,
  which the signature predicate also records, with the pseudonym of the key; `OneSetup` makes the
  key of a pseudonym unique.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_ShHh.Theory
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace aletheaD_vot_ShHh

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- The usage of the device key of the voter `H`. -/
def devUsage (H : Bytes) : Usage := { type := "DevKey", tag := "", data := some H }

/-- `m` encrypts a normal vote `v` that `H` sent. -/
def votedBy (H m : Bytes) (tr : ExecTrace) : Prop :=
  ∃ v r p D j, m = encp(v, r, p) ∧ IsNormal sig v ∧
    ActionAt tr j (LAction.user (Action.Send H D v))

theorem votedBy_later {H m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : votedBy H m tr1) :
    votedBy H m tr2 :=
  let ⟨v, r, p, D, j, hm, hn, hj⟩ := h
  ⟨v, r, p, D, j, hm, hn, actionAt_later hle hj⟩

/-- The voter's `H_2` step made a ballot `sg(m, k)` public (`Comm_H_ballot`), for a key `k` with
    the pseudonym of `H`. -/
def fwdBy (H m : Bytes) (tr : ExecTrace) : Prop :=
  ∃ k Hc S j s, ActionAt tr j (LAction.user (Action.Comm_H_ballot Hc S sg(m, k))) ∧
    ActionAt tr s (LAction.user (Action.Pseudonym H pk(k)))

theorem fwdBy_later {H m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : fwdBy H m tr1) :
    fwdBy H m tr2 :=
  let ⟨k, Hc, S, j, s, hj, hs⟩ := h
  ⟨k, Hc, S, j, s, actionAt_later hle hj, actionAt_later hle hs⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := ∀ H, u = devUsage H → votedBy H m tr.erase ∧ fwdBy H m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ hle h H hu
    exact ⟨votedBy_later (Trace.erase.mono tr1 tr2 hle) (h H hu).1, fwdBy_later (Trace.erase.mono tr1 tr2 hle) (h H hu).2⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The label of the long-term keys of `X`: corrupt iff `X` is the server `'S'`. -/
def ltkLabel (X : Bytes) : Label := Label.ofProp (X = pub "S")

/-- A long-term key of `X`. -/
def keyOf (X l : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage Usage.nothing tr

/-- The device key `k` of the voter `H`, with its pseudonym. -/
def devKey (k H : Bytes) (tr : ProofTrace) : Prop :=
  (k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage (devUsage H) tr) ∧
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Pseudonym H pk(k)))

theorem devKey_later {k H : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : devKey k H tr1) :
    devKey k H tr2 :=
  ⟨lift3 hle h.1, let ⟨j, hj⟩ := h.2; ⟨j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩⟩

def isVoter (H : Bytes) : Prop := H = pub "H1" ∨ H = pub "H2"

/-- A message `x` on the secure channel from `A` to `B`: publishable, and sent with `Send` by a
    voter; or, from a device, a ballot `sg(m, k)` of the device key of `H` with publishable `m`
    encrypting a vote of `H`. -/
def chanS (A B x : Bytes) (tr : ProofTrace) : Prop :=
  (x.Publishable tr ∧ (isVoter A → ∃ j, ActionAt tr.erase j (LAction.user (Action.Send A B x)))) ∨
    ((A = pub "D1" ∨ A = pub "D2") ∧ ∃ m k H, x = sg(m, k) ∧ m.Publishable tr ∧
      devKey k H tr ∧ votedBy H m tr.erase)

theorem chanS_later {A B x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chanS A B x tr1) :
    chanS A B x tr2 := by
  have he := Trace.erase.mono tr1 tr2 hle
  rcases h with ⟨h, hs⟩ | ⟨hA, m, k, H, hx, hm, hk, hv⟩
  · exact .inl ⟨Bytes.Publishable.mono_fast _ _ _ hle h, fun hA => let ⟨j, hj⟩ := hs hA; ⟨j, actionAt_later he hj⟩⟩
  · exact .inr ⟨hA, m, k, H, hx, Bytes.Publishable.mono_fast _ _ _ hle hm, devKey_later hle hk, votedBy_later he hv⟩

/-- The board's device keys `U = pk(ka) + pk(kb)`: of two different voters. -/
def spkInv (U : Bytes) (tr : ProofTrace) : Prop :=
  ∀ ka kb, U = union(pk(ka), pk(kb)) →
    ∃ Ha Hb, Ha ≠ Hb ∧ devKey ka Ha tr ∧ devKey kb Hb tr

/-- A message `m` on the authentic channel of `A`: publishable; the board's device keys, logged
    by `BB_pskDs`; the board's tally, logged by `BB_tal`. -/
def authInv (A m : Bytes) (tr : ProofTrace) : Prop :=
  m.Publishable tr ∧
    (∀ U, m = ⟪pub "spkDSG", U⟫ → spkInv U tr ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.BB_pskDs (pub "BB") m))) ∧
    (∀ V, m = ⟪pub "v", V⟫ → A = pub "BB" →
      ∃ j, ActionAt tr.erase j (LAction.user (Action.BB_tal A m)))

theorem authInv_later {A m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : authInv A m tr1) :
    authInv A m tr2 := by
  have he := Trace.erase.mono tr1 tr2 hle
  refine ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, fun U hU => ?_, fun V hV hA => ?_⟩
  · obtain ⟨hs, j, hj⟩ := h.2.1 U hU
    refine ⟨fun ka kb hk => ?_, j, actionAt_later he hj⟩
    obtain ⟨Ha, Hb, hne, ha, hb⟩ := hs ka kb hk
    exact ⟨Ha, Hb, hne, devKey_later hle ha, devKey_later hle hb⟩
  · obtain ⟨j, hj⟩ := h.2.2 V hV hA
    exact ⟨j, actionAt_later he hj⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_S A B x => chanS A B x tr
    | .Sec A B x => chanS A B x tr
    | .In_S A B x => chanS A B x tr
    | .Out_A A m => authInv A m tr
    | .Auth A m => authInv A m tr
    | .In_A A m => authInv A m tr
    | .Ltk X l => keyOf X l tr
    | .AgSt_D0 D x => (D = pub "D1" ∨ D = pub "D2") ∧
        ∀ H S pkS sk, x = ⟪H, S, pkS, sk⟫ → isVoter H ∧ pkS.Publishable tr ∧ devKey sk H tr
    | .AgSt_A0 _ x => ∀ S BB pkS, x = ⟪S, BB, pkS⟫ → BB = pub "BB"
    | .AgSt_BB0 BB _ => BB = pub "BB"
    | .AgSt_S0 S x => S = pub "S" ∧ ∀ sk p, x = ⟪sk, p⟫ → sk.Publishable tr ∧
        ∀ ka kb, p = union(pk(ka), pk(kb)) → ∃ Ha Hb, devKey ka Ha tr ∧ devKey kb Hb tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact chanS_later hle h
      | exact authInv_later hle h
      | exact lift3 hle h
      | exact h
      | exact ⟨h.1, fun H S pkS sk hx => let ⟨a, b, c⟩ := h.2 H S pkS sk hx;
          ⟨a, Bytes.Publishable.mono_fast _ _ _ hle b, devKey_later hle c⟩⟩
      | exact ⟨h.1, fun sk p hx => ⟨Bytes.Publishable.mono_fast _ _ _ hle (h.2 sk p hx).1, fun ka kb hk =>
          let ⟨Ha, Hb, ha, hb⟩ := (h.2 sk p hx).2 ka kb hk; ⟨Ha, Hb, devKey_later hle ha, devKey_later hle hb⟩⟩⟩

/-- What the auditor's `A_1` step established, for its proof `z` of the votes. -/
def eligInv (A z : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  ∀ p bp1 bp2 v1 v2 pkS, z = verzkp(p, ⟪bp1, bp2⟫, ⟪v1, v2⟫, pkS) →
    (∀ V, LAction.user (Action.Learn_A_Vs A ⟪pub "v", V⟫) ∈ acts → V = union(v1, v2)) ∧
    ∃ ka kb Ha Hb, Ha ≠ Hb ∧ votedBy Ha bp1 tr.erase ∧ votedBy Hb bp2 tr.erase ∧
      IsNormal sig pk(ka) ∧ IsNormal sig pk(kb) ∧
      (∃ s, ActionAt tr.erase s (LAction.user (Action.Pseudonym Ha pk(ka)))) ∧
      (∃ s, ActionAt tr.erase s (LAction.user (Action.Pseudonym Hb pk(kb)))) ∧
      (∀ U, LAction.user (Action.Learn_A_spkDSG A ⟪pub "spkDSG", U⟫) ∈ acts →
        U = union(pk(ka), pk(kb))) ∧
      (∃ j, ActionAt tr.erase j (LAction.user (Action.BB_tal (pub "BB")
        ⟪pub "v", union(v1, v2)⟫))) ∧
      (∃ j, ActionAt tr.erase j (LAction.user (Action.BB_pskDs (pub "BB")
        ⟪pub "spkDSG", union(pk(ka), pk(kb))⟫)))

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .SecretKeyD k => k.Invariant tr ∧ k.label tr = Label.secret
    | .VerifyA2 A z => eligInv A z acts tr
    | .Learn_S_ballot _ b => ∃ m k H, b = sg(m, k) ∧
        (∃ s, ActionAt tr.erase s (LAction.user (Action.Pseudonym H pk(k)))) ∧ fwdBy H m tr.erase
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## Terms -/

theorem app_union (args : List Bytes) : app sig "union" args = mkUnion args := by
  simp [Tamarin.app, sig_multiset]

theorem union_comm (a b : Bytes) : union(a, b) = union(b, a) := by
  rw [app_union, app_union, mkUnion_comm]

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := app_free sig_known rfl (by decide)
theorem hsg (m k : Bytes) : sg(m, k) = node "sg" [m, k] := app_free sig_known rfl (by decide)

theorem pk_inj {a b : Bytes} (h : pk(a) = pk(b)) : a = b := by
  rw [hpk, hpk] at h; simpa using (node_inj h).2

theorem encp_inj {a b c d e f : Bytes} (h : encp(a, b, c) = encp(d, e, f)) :
    a = d ∧ b = e ∧ c = f := by
  rw [app_free sig_known rfl (by decide), app_free sig_known rfl (by decide)] at h; simpa using (node_inj h).2

theorem verzkp_inj {a b c d a' b' c' d' : Bytes}
    (h : verzkp(a, b, c, d) = verzkp(a', b', c', d')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [app_free sig_known rfl (by decide), app_free sig_known rfl (by decide)] at h; simpa using (node_inj h).2

theorem tuple2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem tuple3_inj {a b c d e f : Bytes} (h : ⟪a, b, c⟫ = ⟪d, e, f⟫) :
    a = d ∧ b = e ∧ c = f := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-- A tagged message whose tag is not `t` is not `<t, x>`. -/
theorem tag_ne {s t : String} (h : s ≠ t) {x y : Bytes} : ⟪pub s, x⟫ ≠ ⟪pub t, y⟫ :=
  fun e => pub_ne h (tuple_head e)

theorem pk_normal {k : Bytes} (hk : IsNormal sig k) : IsNormal sig pk(k) :=
  .app "pk" [k] (by simp only [List.length_cons, List.length_nil]; decide) (by simp [hk])

/-- Two unions of two public keys, the first of fresh keys. -/
theorem union_pk_eq {a b c d : Bytes} (ha : isFresh a = true) (hb : isFresh b = true)
    (h : union(pk(a), pk(b)) = union(pk(c), pk(d))) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [app_union, hpk] at h
  have hg : ∀ x, isFresh x = true → UGood (node "pk" [x]) := fun x hx =>
    .app "pk" [x] (by decide) (fun y hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      exact .atom _ (view_none_of_fresh bytes_disjoint hx))
  rcases union2_eq (hg a ha) (hg b hb) (unionArgs_node (by decide)) (unionArgs_node (by decide)) h with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨by simpa using (node_inj h1).2, by simpa using (node_inj h2).2⟩
  · exact .inr ⟨by simpa using (node_inj h1).2, by simpa using (node_inj h2).2⟩

/-- A multiset union of publishable values is publishable. -/
theorem union_pub {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (app sig "union" args).Publishable tr := by
  rw [app_union]
  exact mkUnion_publishable h

/-- **An encryption `encp(v, r, p)` is publishable** if its vote `v` and key `p` are. -/
theorem encp_pub {tr : ProofTrace} {v r p : Bytes} (hv : v.Publishable tr) (hr : r.Invariant tr)
    (hp : p.Publishable tr) : (node "encp" [v, r, p]).Publishable tr := by
  have hsh : shape "encp" [v, r, p] = .aenc v p := by
    rw [shape_role (ρ := .penc) (by decide) (by decide)]; rfl
  refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hv.1
    · exact hr
    · exact hp.1
  · rw [hsh]
    simp only [invExtra]
    refine ⟨?_, .inr hp⟩
    cases hk : pkKey? p with
    | some k =>
      have hpi := hp.1
      rw [pkKey?_some hk, node_Invariant] at hpi
      exact ⟨Bytes.wellFormed_of_invariant k tr (hpi.1 k (by simp)), .inr hv⟩
    | none => exact hv
  · rw [node_label]
    have : labelRule tr "encp" [v, r, p] (·.label tr) = Label.pub := by
      unfold labelRule
      rw [hsh]
      simp [destructors]
    rw [this]
    exact fun _ _ c => c

/-- With the encryption predicate `False`, a publishable `encp(v, r, p)` has a publishable `v`. -/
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

/-- `authInv` of a publishable message with a tag other than `'spkDSG'` and `'v'`. -/
theorem authInv_tag {A x : Bytes} {s : String} {tr : ProofTrace} (h1 : s ≠ "spkDSG") (h2 : s ≠ "v")
    (hp : ⟪pub s, x⟫.Publishable tr) : authInv A ⟪pub s, x⟫ tr :=
  ⟨hp, fun _ hk => absurd hk (tag_ne h1), fun _ hv => absurd hv (tag_ne h2)⟩

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

theorem dev_usage {k H : Bytes} {tr : ProofTrace} (hk : devKey k H tr) : k.usage tr = devUsage H := by
  rcases hk.1.2.2 with h | h
  · exact h
  · exfalso
    have hc := corrupt_of_canFlow h
    rw [hk.1.2.1] at hc
    exact Label.not_isCorrupt_secret _ hc

/-- A publishable ballot under the device key of `H` encrypts a vote that `H` sent. -/
theorem dev_signed {k H m : Bytes} {tr : ProofTrace} (hk : devKey k H tr)
    (h : sg(m, k).Publishable tr) : votedBy H m tr.erase := by
  rw [hsg] at h
  rcases (recSig_inv (by decide) (by decide) h).2 with h' | h'
  · exact (h' H (dev_usage hk)).1
  · exfalso
    have hc := corrupt_of_canFlow h'.2
    rw [hk.1.2.1] at hc
    exact Label.not_isCorrupt_secret _ hc

/-- A publishable ballot under the device key of `H` was made public by the voter. -/
theorem dev_fwd {k H m : Bytes} {tr : ProofTrace} (hk : devKey k H tr)
    (h : sg(m, k).Publishable tr) : fwdBy H m tr.erase := by
  rw [hsg] at h
  rcases (recSig_inv (by decide) (by decide) h).2 with h' | h'
  · exact (h' H (dev_usage hk)).2
  · exfalso
    have hc := corrupt_of_canFlow h'.2
    rw [hk.1.2.1] at hc
    exact Label.not_isCorrupt_secret _ hc

/-! ## The rules keep the invariant -/

theorem chanOutS_ok : RuleInv ChanOut_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_S σ.A σ.B σ.x))) (by simp [ChanOut_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanOut_S]⟩⟩
  intro c hc
  simp only [ChanOut_S, List.mem_singleton] at hc
  subst hc
  exact chanS_later hle h⟩

theorem chanInS_ok : RuleInv ChanIn_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sec σ.A σ.B σ.x))) (by simp [ChanIn_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_S]⟩⟩
  intro c hc
  simp only [ChanIn_S, List.mem_singleton] at hc
  subst hc
  exact chanS_later hle h⟩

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

/-- The labels and usages of `Setup`'s device keys. -/
def setupL (i : Nat) : (Bytes → Label) × Usage :=
  (fun _ => Label.secret, devUsage (if i = 0 then pub "H1" else pub "H2"))

theorem setup_ok : RuleInvF Setup (fun _ i => setupL i) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  have hS := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "S") σ.skS))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hS
  have hS : keyOf (pub "S") σ.skS tr := hS
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  have hf0 := (hfresh 0 (by decide)).1
  have hf1 := (hfresh 1 (by decide)).1
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact ⟨h0.1, h0.2.1⟩ | exact ⟨h1.1, h1.2.1⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ a ∈ Setup.actions σ fr, ActionAt tr'.erase j (LAction.user a) :=
    ⟨_, fun a ha => actionAt_of_loggedAt hlog ha⟩
  have h0' := lift3 hle h0
  have h1' := lift3 hle h1
  have hd0 : devKey fr[0] (pub "H1") tr' :=
    ⟨h0', j, hj _ (by simp [Setup] <;> first | exact Or.inl rfl | exact Or.inr rfl)⟩
  have hd1 : devKey fr[1] (pub "H2") tr' :=
    ⟨h1', j, hj _ (by simp [Setup] <;> first | exact Or.inl rfl | exact Or.inr rfl)⟩
  have hS' := lift3 hle hS
  have hskS : σ.skS.Publishable tr' := ⟨hS'.1, by rw [hS'.2.1]; exact fun _ _ _ => rfl⟩
  have hpkS : pk(σ.skS).Publishable tr' := by rw [hpk]; exact pk_publishable hS'.1
  have hpk0 : pk(fr[0]).Publishable tr' := by rw [hpk]; exact pk_publishable h0'.1
  have hpk1 : pk(fr[1]).Publishable tr' := by rw [hpk]; exact pk_publishable h1'.1
  have hU : union(pk(fr[0]), pk(fr[1])).Publishable tr' := by
    refine union_pub ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hpk0, hpk1⟩
  have hspk : spkInv union(pk(fr[0]), pk(fr[1])) tr' := by
    intro ka kb hk
    rcases union_pk_eq hf0 hf1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨pub "H1", pub "H2", pub_ne (by decide), hd0, hd1⟩
    · exact ⟨pub "H2", pub "H1", pub_ne (by decide), hd1, hd0⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · refine ⟨Or.inl rfl, fun H S pkS sk hx => ?_⟩
      obtain ⟨rfl, -, rfl, rfl⟩ := tuple4_inj hx
      exact ⟨Or.inl rfl, hpkS, hd0⟩
    · refine ⟨Or.inr rfl, fun H S pkS sk hx => ?_⟩
      obtain ⟨rfl, -, rfl, rfl⟩ := tuple4_inj hx
      exact ⟨Or.inr rfl, hpkS, hd1⟩
    · intro S BB pkS hx
      exact (tuple3_inj hx).2.1.symm
    · rfl
    · refine ⟨tuple_pub (by simp) ?_, fun U hU' => ?_, fun _ hv => absurd hv (tag_ne (by decide))⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hU⟩
      · obtain ⟨-, rfl⟩ := tuple2_inj hU'
        exact ⟨hspk, j, hj _ (by simp [Setup])⟩
    · refine ⟨rfl, fun sk p hx => ?_⟩
      obtain ⟨rfl, rfl⟩ := tuple2_inj hx
      refine ⟨hskS, fun ka kb hk => ?_⟩
      obtain ⟨Ha, Hb, -, ha, hb⟩ := hspk ka kb hk
      exact ⟨Ha, Hb, ha, hb⟩
  · intro o ho
    simp [Setup] at ho⟩

theorem h1_ok : RuleInv H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, H_1, ActInv.inv], fun tr' _ _ hlog => ⟨?_, by simp [H_1]⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro c hc
  simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact .inl ⟨isPub_publishable hwf.2.2.2 tr', fun _ => ⟨j, hj _ (by simp [H_1])⟩⟩⟩

theorem d1_ok : RuleInv D_1 (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫))) (by simp [D_1])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.H σ.D σ.v))) (by simp [D_1])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : (σ.D = pub "D1" ∨ σ.D = pub "D2") ∧ ∀ H S pkS sk, ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫ =
      ⟪H, S, pkS, sk⟫ → isVoter H ∧ pkS.Publishable tr ∧ devKey sk H tr := h1
  have h2 : chanS σ.H σ.D σ.v tr := h2
  obtain ⟨hD, h1⟩ := h1
  obtain ⟨hH, hpkS, hdev⟩ := h1 σ.H σ.S σ.pkS σ.sskD rfl
  obtain ⟨hv, j, hsend⟩ : σ.v.Publishable tr ∧ ∃ j, ActionAt tr.erase j (LAction.user (Action.Send σ.H σ.D σ.v)) := by
    rcases h2 with ⟨h2, hs⟩ | ⟨hA, -⟩
    · exact ⟨h2, hs hH⟩
    · rcases hH with h | h <;> rcases hA with h' | h' <;> exact absurd (h.symm.trans h') (pub_ne (by decide))
  have hr0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [D_1]⟩⟩
  · simp [eventInv_mkInstance, D_1, ActInv.inv]
  have hr := lift3 hle hr0
  have hdev' := devKey_later hle hdev
  intro c hc
  simp only [D_1, List.mem_singleton] at hc
  subst hc
  refine Or.inr ⟨hD, _, σ.sskD, σ.H, rfl, ?_, hdev',
    ⟨σ.v, _, σ.pkS, σ.D, j, rfl, hwf.2.2.2.2.2, actionAt_later (Trace.erase.mono _ _ hle) hsend⟩⟩
  rw [app_free (f := "encp") sig_known rfl (by decide)]
  exact encp_pub (Bytes.Publishable.mono_fast _ _ _ hle hv) hr.1 (Bytes.Publishable.mono_fast _ _ _ hle hpkS)⟩

theorem h2_ok : RuleInv H_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_S σ.D σ.H σ.b))) (by simp [H_2])
  simp only [Prem.fact, stateInv_user] at h
  have h : chanS σ.D σ.H σ.b tr := h
  refine ⟨by simp [eventInv_mkInstance, H_2, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [H_2, List.mem_singleton] at hc
    subst hc
    trivial
  · obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    intro o ho
    simp only [H_2, List.mem_singleton] at ho
    subst ho
    rcases h with ⟨h, -⟩ | ⟨-, m, k, H, hb, hm, hk, hvote⟩
    · exact Bytes.Publishable.mono_fast _ _ _ hle h
    · have hk' := devKey_later hle hk
      have hc : ActionAt tr'.erase j (LAction.user (Action.Comm_H_ballot σ.H σ.S σ.b)) := hj _ (by simp [H_2])
      rw [hb] at hc
      obtain ⟨s, hs⟩ := hk'.2
      rw [hb, hsg]
      refine recSig_publishable (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle hm) hk'.1.1
        (.inl fun H' hu => ?_)
      rw [dev_usage hk'] at hu
      have hH' : H = H' := by simp only [devUsage, Usage.mk.injEq, Option.some.injEq, true_and] at hu; exact hu
      subst hH'
      exact ⟨votedBy_later (Trace.erase.mono _ _ hle) hvote, k, σ.H, σ.S, j, s, hc, hs⟩⟩

theorem h3_ok : RuleInv H_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, H_3, ActInv.inv], fun _ _ _ _ => ⟨by simp [H_3], by simp [H_3]⟩⟩⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_A0 σ.A ⟪σ.S, σ.BB, σ.pkS⟫))) (by simp [A_1])
  have hb := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB ⟪pub "b",
    union(sg(σ.bPrimea, σ.sskDa), sg(σ.bPrimeb, σ.sskDb))⟫))) (by simp [A_1])
  have hv := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB
    ⟪pub "v", union(σ.va, σ.vb)⟫))) (by simp [A_1])
  have hk := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB ⟪pub "spkDSG",
    union(pk(σ.sskDa), pk(σ.sskDb))⟫))) (by simp [A_1])
  simp only [Prem.fact, stateInv_user] at h0 hb hv hk
  have h0 : ∀ S BB pkS, ⟪σ.S, σ.BB, σ.pkS⟫ = ⟪S, BB, pkS⟫ → BB = pub "BB" := h0
  have hb : authInv σ.BB ⟪pub "b",
    union(sg(σ.bPrimea, σ.sskDa), sg(σ.bPrimeb, σ.sskDb))⟫ tr := hb
  have hv : authInv σ.BB ⟪pub "v", union(σ.va, σ.vb)⟫ tr := hv
  have hk : authInv σ.BB ⟪pub "spkDSG",
    union(pk(σ.sskDa), pk(σ.sskDb))⟫ tr := hk
  have hBB := h0 _ _ _ rfl
  obtain ⟨hspk, jp, hjp⟩ := hk.2.1 _ rfl
  obtain ⟨Ha, Hb, hne, hda, hdb⟩ := hspk σ.sskDa σ.sskDb rfl
  obtain ⟨jt, hjt⟩ := hv.2.2 _ rfl hBB
  rw [hBB] at hjt
  have hsgs := union_args_publishable sig_multiset
    (tuple_args_publishable sig_known rfl hb.1 (by simp) _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have hva := dev_signed hda (hsgs sg(σ.bPrimea, σ.sskDa) (by simp))
  have hvb := dev_signed hdb (hsgs sg(σ.bPrimeb, σ.sskDb) (by simp))
  obtain ⟨-, -, -, -, -, hna, -, hnb, -⟩ := hwf
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [A_1], by simp [A_1]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  intro p bp1 bp2 v1 v2 pkS hz
  obtain ⟨-, h1, h2, -⟩ := verzkp_inj hz
  obtain ⟨rfl, rfl⟩ := tuple2_inj h1
  obtain ⟨rfl, rfl⟩ := tuple2_inj h2
  refine ⟨fun V hV => ?_, σ.sskDa, σ.sskDb, Ha, Hb, hne, hva, hvb, pk_normal hna, pk_normal hnb, hda.2, hdb.2,
    fun U hU => ?_, ⟨jt, hjt⟩, ⟨jp, hjp⟩⟩
  · simp only [A_1, List.map, List.mem_cons, LAction.user.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false, Action.Learn_A_Vs.injEq, true_and] at hV
    first | exact (tuple2_inj hV).2 | exact (tuple2_inj hV).2.symm
  · simp only [A_1, List.map, List.mem_cons, LAction.user.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false, Action.Learn_A_spkDSG.injEq, true_and] at hU
    first | exact (tuple2_inj hU).2 | exact (tuple2_inj hU).2.symm⟩

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_BB0 σ.BB
    ⟪σ.S, pub "spkDSG", union(σ.spkDa, σ.spkDb)⟫))) (by simp [BB])
  have h1 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "b", union(σ.ba, σ.bbb)⟫))) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "bPrime", union(σ.bPrimea, σ.bPrimeb)⟫))) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "v", union(σ.va, σ.vb)⟫))) (by simp [BB])
  have h4 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "zkp", σ.p⟫))) (by simp [BB])
  simp only [Prem.fact, stateInv_user] at h0 h1 h2 h3 h4
  have g1 : ⟪pub "b", union(σ.ba, σ.bbb)⟫.Publishable tr := h1.1
  have g2 : ⟪pub "bPrime", union(σ.bPrimea, σ.bPrimeb)⟫.Publishable tr := h2.1
  have g3 : ⟪pub "v", union(σ.va, σ.vb)⟫.Publishable tr := h3.1
  have g4 : ⟪pub "zkp", σ.p⟫.Publishable tr := h4.1
  have hBB : σ.BB = pub "BB" := h0
  refine ⟨by simp [eventInv_mkInstance, BB, ActInv.inv], fun tr' hle _ hlog => ⟨?_, by simp [BB]⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro c hc
  simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g1)
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g2)
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle g3, fun _ hk => absurd hk (tag_ne (by decide)),
      fun _ _ _ => ⟨j, hj _ (by simp [BB])⟩⟩
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g4)⟩

theorem s1_ok : RuleInv S_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S
    ⟪σ.skS, union(pk(σ.sskDa), pk(σ.sskDb))⟫))) (by simp [S_1])
  have ha := hprems (Prem.linear (LFact.In sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa))) (by simp [S_1])
  have hb := hprems (Prem.linear (LFact.In sg(encp(σ.vb, σ.rb, pk(σ.skS)), σ.sskDb))) (by simp [S_1])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at ha hb
  have h1 : σ.S = pub "S" ∧ ∀ sk p, ⟪σ.skS, union(pk(σ.sskDa),
      pk(σ.sskDb))⟫ = ⟪sk, p⟫ → sk.Publishable tr ∧
      ∀ ka kb, p = union(pk(ka), pk(kb)) → ∃ Ha Hb, devKey ka Ha tr ∧ devKey kb Hb tr := h1
  obtain ⟨hS, h1⟩ := h1
  obtain ⟨Ha, Hb, hda, hdb⟩ := (h1 σ.skS _ rfl).2 σ.sskDa σ.sskDb rfl
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [S_1]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha'
    simp only [S_1, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · exact ⟨_, σ.sskDa, Ha, rfl, hda.2, dev_fwd hda ha⟩
    · exact ⟨_, σ.sskDb, Hb, rfl, hdb.2, dev_fwd hdb hb⟩
  have hsk := Bytes.Publishable.mono_fast _ _ _ hle (h1 σ.skS _ rfl).1
  have ha' := Bytes.Publishable.mono_fast _ _ _ hle ha
  have hb' := Bytes.Publishable.mono_fast _ _ _ hle hb
  have hea : encp(σ.va, σ.ra, pk(σ.skS)).Publishable tr' := by
    have h := ha'
    rw [hsg] at h
    exact (recSig_inv (by decide) (by decide) h).1
  have heb : encp(σ.vb, σ.rb, pk(σ.skS)).Publishable tr' := by
    have h := hb'
    rw [hsg] at h
    exact (recSig_inv (by decide) (by decide) h).1
  have hva : σ.va.Publishable tr' := by
    have h := hea
    rw [app_free sig_known rfl (by decide)] at h
    exact encp_msg h
  have hvb : σ.vb.Publishable tr' := by
    have h := heb
    rw [app_free sig_known rfl (by decide)] at h
    exact encp_msg h
  have hz : zkp(⟪encp(σ.va, σ.ra, pk(σ.skS)), encp(σ.vb, σ.rb, pk(σ.skS))⟫, ⟪σ.va, σ.vb⟫, σ.skS).Publishable tr' := by
    rw [app_free sig_known rfl (by decide)]
    refine node_publishable ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨tuple_pub (by simp) (by simp [hea, heb]), tuple_pub (by simp) (by simp [hva, hvb]), hsk⟩
  intro c hc
  simp only [S_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · trivial
  · refine authInv_tag (by decide) (by decide) (tuple_pub (by simp) ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, union_pub (by simp [ha', hb'])⟩
  · refine authInv_tag (by decide) (by decide) (tuple_pub (by simp) ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, union_pub (by simp [hea, heb])⟩
  · refine ⟨tuple_pub (by simp) ?_, fun _ hk => absurd hk (tag_ne (by decide)),
      fun _ _ hA => absurd (hS.symm.trans hA) (pub_ne (by decide))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, union_pub (by simp [hva, hvb])⟩
  · refine authInv_tag (by decide) (by decide) (tuple_pub (by simp) ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, hz⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOutS_ok.toF⟩
  · exact ⟨_, chanInS_ok.toF⟩
  · exact ⟨_, chanOutA_ok.toF⟩
  · exact ⟨_, chanInA_ok.toF⟩
  · exact ⟨_, pki_ok.toF⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, h1_ok.toF⟩
  · exact ⟨_, d1_ok.toF⟩
  · exact ⟨_, h2_ok.toF⟩
  · exact ⟨_, s1_ok.toF⟩
  · exact ⟨_, bb_ok.toF⟩
  · exact ⟨_, a1_ok.toF⟩
  · exact ⟨_, h3_ok.toF⟩

/-! ## The lemmas -/

/-- **`secretSskD`**, proven with Bob DyLean's methodology: the device keys have the label `secret`. -/
theorem secretSskD_proof : secretSskD := by
  intro tr h _ _ sskD i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, -, -, hki, hkl⟩ := act_inv hinv hi
  obtain ⟨hkj, hc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkj),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
  exact Label.not_isCorrupt_secret _ hc

section

variable {es : List (Entry Fact Action)}

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- `Pseudonym(H, x)` is logged by `Setup`. -/
theorem pseud_setup (hes : ReachableE rules es) {a : Nat} {H x : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.Pseudonym H x))) :
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat),
      StepAt rules es pre Setup σ hs ∧ a = pre.length + Setup.nFresh ∧
      Action.Pseudonym H x ∈ Setup.actions σ (freshVec pre.length Setup.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, H_1, D_1, H_2, S_1, BB,
    A_1, H_3] at hact; done)
  exact ⟨pre, σ, hs, hstep, rfl, hact⟩

end

/-- **The key of a pseudonym is unique** (`OneSetup`). -/
theorem pseud_unique {tr : ExecTrace} (h : tr.Reachable transition) (hos : OneSetup tr) {a b : Nat}
    {H k k' : Bytes} (ha : ActionAt tr a (LAction.user (Action.Pseudonym H pk(k))))
    (hb : ActionAt tr b (LAction.user (Action.Pseudonym H pk(k')))) : k = k' := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, σ, hs, hst, rfl, hm⟩ := pseud_setup hes ha
  obtain ⟨p', σ', hs', hst', rfl, hm'⟩ := pseud_setup hes hb
  have e1 := act_of_step hst (a := Action.Setup) (by simp [Setup])
  have e2 := act_of_step hst' (a := Action.Setup) (by simp [Setup])
  have hl := hos _ _ ⟨e1, e2⟩
  have h1 := hst.event
  have h2 := hst'.event
  rw [← hl, h1] at h2
  simp only [Option.some.injEq, Entry.ev.injEq] at h2
  have hm2 : LAction.user (Action.Pseudonym H pk(k)) ∈ (Setup.instAt σ' hs' p'.length).actions := by
    rw [← h2]
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]
    exact ⟨_, hm, rfl⟩
  simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq] at hm2
  obtain ⟨a', ha', he⟩ := hm2
  subst he
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Action.Pseudonym.injEq] at ha' hm'
  rcases ha' with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rcases hm' with ⟨h, e'⟩ | ⟨h, e'⟩
  all_goals first
    | exact absurd h (pub_ne (by decide))
    | exact pk_inj (e.trans e'.symm)

/-- **`ballotsFromVoters`**, proven with Bob DyLean's methodology: the server's ballot is
    publishable and under a device key, so the voter made it public, under the key of the same
    pseudonym, which is the same key (`OneSetup`). -/
theorem ballotsFromVoters_proof : ballotsFromVoters := by
  intro tr h _ hres S b i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, -, -, m, k, H, rfl, ⟨s, hs⟩, k', Hc, S', j, s', hc, hs'⟩ := act_inv hinv hi
  rw [Trace.erase_prefix] at hs hc hs'
  obtain rfl := pseud_unique h hres.1 (actionAt_prefix hs).2 (actionAt_prefix hs').2
  exact ⟨Hc, S', j, (actionAt_prefix hc).2⟩

/-- **`EligVerif_1`**, proven with Bob DyLean's methodology: the auditor's step read the two
    ballots under the board's device keys of two different voters; they encrypt the votes that the
    voters sent, which are the tallied votes. -/
theorem EligVerif_1_proof : EligVerif_1 := by
  intro tr h _ _ A a votes spkDSG sk xa ra xb rb ⟨hspk, hv, hver⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hel⟩ := act_inv hinv hver
  obtain ⟨hV, ka, kb, Ha, Hb, hne, hva, hvb, hnka, hnkb, ⟨s1, hs1⟩, ⟨s2, hs2⟩, hU, ⟨jt, hjt⟩, ⟨jp, hjp⟩⟩ :=
    hel _ _ _ _ _ _ rfl
  obtain ⟨ri1, hri1, hm1⟩ := hv
  obtain ⟨ri2, hri2, hm2⟩ := hspk
  obtain rfl := eventLoggedAt_unique hri hri1
  obtain rfl := eventLoggedAt_unique hri hri2
  have hvotes := hV _ hm1
  have hspk' := hU _ hm2
  obtain ⟨u1, r1, q1, D1, j1, he1, hn1, hj1⟩ := hva
  obtain ⟨u2, r2, q2, D2, j2, he2, hn2, hj2⟩ := hvb
  have hu1 := (encp_inj he1).1
  have hu2 := (encp_inj he2).1
  subst hvotes hspk'
  rw [Trace.erase_prefix] at hjt hjp hs1 hs2 hj1 hj2
  refine ⟨jt, jp, pub "BB", u1, hn1, u2, hn2, Ha, Hb, D1, D2, pk(ka), hnka, pk(kb), hnkb,
    j1, j2, s1, s2, (actionAt_prefix hjt).2, (actionAt_prefix hjp).2, ?_, (actionAt_prefix hj1).2,
    (actionAt_prefix hj2).2, hne, rfl, (actionAt_prefix hs1).2, (actionAt_prefix hs2).2⟩
  rw [← hu1, ← hu2]
  all_goals first | rfl | exact union_comm _ _

/-- **`EligVerif_2`**, proven with Bob DyLean's methodology: the auditor's step read the two
    ballots under the board's device keys of two different voters; they encrypt the votes that the
    voters sent, which are the tallied votes. -/
theorem EligVerif_2_proof : EligVerif_2 := by
  intro tr h _ _ A a votes spkDSG sk xa ra xb rb ⟨hspk, hv, hver⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hel⟩ := act_inv hinv hver
  obtain ⟨hV, ka, kb, Ha, Hb, hne, hva, hvb, hnka, hnkb, ⟨s1, hs1⟩, ⟨s2, hs2⟩, hU, ⟨jt, hjt⟩, ⟨jp, hjp⟩⟩ :=
    hel _ _ _ _ _ _ rfl
  obtain ⟨ri1, hri1, hm1⟩ := hv
  obtain ⟨ri2, hri2, hm2⟩ := hspk
  obtain rfl := eventLoggedAt_unique hri hri1
  obtain rfl := eventLoggedAt_unique hri hri2
  have hvotes := hV _ hm1
  have hspk' := hU _ hm2
  obtain ⟨u1, r1, q1, D1, j1, he1, hn1, hj1⟩ := hva
  obtain ⟨u2, r2, q2, D2, j2, he2, hn2, hj2⟩ := hvb
  have hu1 := (encp_inj he1).1
  have hu2 := (encp_inj he2).1
  subst hvotes hspk'
  rw [Trace.erase_prefix] at hjt hjp hs1 hs2 hj1 hj2
  refine ⟨jt, jp, pub "BB", u1, hn1, u2, hn2, Ha, Hb, D1, D2, pk(ka), hnka, pk(kb), hnkb,
    j1, j2, s1, s2, (actionAt_prefix hjt).2, (actionAt_prefix hjp).2, ?_, (actionAt_prefix hj1).2,
    (actionAt_prefix hj2).2, hne, rfl, (actionAt_prefix hs1).2, (actionAt_prefix hs2).2⟩
  rw [← hu1, ← hu2]
  all_goals first | rfl | exact union_comm _ _

/-- **`EligVerif_3`**, proven with Bob DyLean's methodology: the auditor's step read the two
    ballots under the board's device keys of two different voters; they encrypt the votes that the
    voters sent, which are the tallied votes. -/
theorem EligVerif_3_proof : EligVerif_3 := by
  intro tr h _ _ A a votes spkDSG sk xa ra xb rb ⟨hspk, hv, hver⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hel⟩ := act_inv hinv hver
  obtain ⟨hV, ka, kb, Ha, Hb, hne, hva, hvb, hnka, hnkb, ⟨s1, hs1⟩, ⟨s2, hs2⟩, hU, ⟨jt, hjt⟩, ⟨jp, hjp⟩⟩ :=
    hel _ _ _ _ _ _ rfl
  obtain ⟨ri1, hri1, hm1⟩ := hv
  obtain ⟨ri2, hri2, hm2⟩ := hspk
  obtain rfl := eventLoggedAt_unique hri hri1
  obtain rfl := eventLoggedAt_unique hri hri2
  have hvotes := hV _ hm1
  have hspk' := hU _ hm2
  obtain ⟨u1, r1, q1, D1, j1, he1, hn1, hj1⟩ := hva
  obtain ⟨u2, r2, q2, D2, j2, he2, hn2, hj2⟩ := hvb
  have hu1 := (encp_inj he1).1
  have hu2 := (encp_inj he2).1
  subst hvotes hspk'
  rw [Trace.erase_prefix] at hjt hjp hs1 hs2 hj1 hj2
  refine ⟨jt, jp, pub "BB", u1, hn1, u2, hn2, Ha, Hb, D1, D2, pk(ka), hnka, pk(kb), hnkb,
    j1, j2, s1, s2, (actionAt_prefix hjt).2, (actionAt_prefix hjp).2, ?_, (actionAt_prefix hj1).2,
    (actionAt_prefix hj2).2, hne, rfl, (actionAt_prefix hs1).2, (actionAt_prefix hs2).2⟩
  rw [← hu1, ← hu2]
  all_goals first | rfl | exact union_comm _ _

/-- **`EligVerif_4`**, proven with Bob DyLean's methodology: the auditor's step read the two
    ballots under the board's device keys of two different voters; they encrypt the votes that the
    voters sent, which are the tallied votes. -/
theorem EligVerif_4_proof : EligVerif_4 := by
  intro tr h _ _ A a votes spkDSG sk xa ra xb rb ⟨hspk, hv, hver⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hel⟩ := act_inv hinv hver
  obtain ⟨hV, ka, kb, Ha, Hb, hne, hva, hvb, hnka, hnkb, ⟨s1, hs1⟩, ⟨s2, hs2⟩, hU, ⟨jt, hjt⟩, ⟨jp, hjp⟩⟩ :=
    hel _ _ _ _ _ _ rfl
  obtain ⟨ri1, hri1, hm1⟩ := hv
  obtain ⟨ri2, hri2, hm2⟩ := hspk
  obtain rfl := eventLoggedAt_unique hri hri1
  obtain rfl := eventLoggedAt_unique hri hri2
  have hvotes := hV _ hm1
  have hspk' := hU _ hm2
  obtain ⟨u1, r1, q1, D1, j1, he1, hn1, hj1⟩ := hva
  obtain ⟨u2, r2, q2, D2, j2, he2, hn2, hj2⟩ := hvb
  have hu1 := (encp_inj he1).1
  have hu2 := (encp_inj he2).1
  subst hvotes hspk'
  rw [Trace.erase_prefix] at hjt hjp hs1 hs2 hj1 hj2
  refine ⟨jt, jp, pub "BB", u1, hn1, u2, hn2, Ha, Hb, D1, D2, pk(ka), hnka, pk(kb), hnkb,
    j1, j2, s1, s2, (actionAt_prefix hjt).2, (actionAt_prefix hjp).2, ?_, (actionAt_prefix hj1).2,
    (actionAt_prefix hj2).2, hne, rfl, (actionAt_prefix hs1).2, (actionAt_prefix hs2).2⟩
  rw [← hu1, ← hu2]
  all_goals first | rfl | exact union_comm _ _

/-- **`EligVerif_5`**, proven with Bob DyLean's methodology: the auditor's step read the two
    ballots under the board's device keys of two different voters; they encrypt the votes that the
    voters sent, which are the tallied votes. -/
theorem EligVerif_5_proof : EligVerif_5 := by
  intro tr h _ _ A a votes spkDSG sk xa ra xb rb ⟨hspk, hv, hver⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hel⟩ := act_inv hinv hver
  obtain ⟨hV, ka, kb, Ha, Hb, hne, hva, hvb, hnka, hnkb, ⟨s1, hs1⟩, ⟨s2, hs2⟩, hU, ⟨jt, hjt⟩, ⟨jp, hjp⟩⟩ :=
    hel _ _ _ _ _ _ rfl
  obtain ⟨ri1, hri1, hm1⟩ := hv
  obtain ⟨ri2, hri2, hm2⟩ := hspk
  obtain rfl := eventLoggedAt_unique hri hri1
  obtain rfl := eventLoggedAt_unique hri hri2
  have hvotes := hV _ hm1
  have hspk' := hU _ hm2
  obtain ⟨u1, r1, q1, D1, j1, he1, hn1, hj1⟩ := hva
  obtain ⟨u2, r2, q2, D2, j2, he2, hn2, hj2⟩ := hvb
  have hu1 := (encp_inj he1).1
  have hu2 := (encp_inj he2).1
  subst hvotes hspk'
  rw [Trace.erase_prefix] at hjt hjp hs1 hs2 hj1 hj2
  refine ⟨jt, jp, pub "BB", u1, hn1, u2, hn2, Ha, Hb, D1, D2, pk(ka), hnka, pk(kb), hnkb,
    j1, j2, s1, s2, (actionAt_prefix hjt).2, (actionAt_prefix hjp).2, ?_, (actionAt_prefix hj1).2,
    (actionAt_prefix hj2).2, hne, rfl, (actionAt_prefix hs1).2, (actionAt_prefix hs2).2⟩
  rw [← hu1, ← hu2]
  all_goals first | rfl | exact union_comm _ _

/-- **`EligVerif_6`**, proven with Bob DyLean's methodology: the auditor's step read the two
    ballots under the board's device keys of two different voters; they encrypt the votes that the
    voters sent, which are the tallied votes. -/
theorem EligVerif_6_proof : EligVerif_6 := by
  intro tr h _ _ A a votes spkDSG sk xa ra xb rb ⟨hspk, hv, hver⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hel⟩ := act_inv hinv hver
  obtain ⟨hV, ka, kb, Ha, Hb, hne, hva, hvb, hnka, hnkb, ⟨s1, hs1⟩, ⟨s2, hs2⟩, hU, ⟨jt, hjt⟩, ⟨jp, hjp⟩⟩ :=
    hel _ _ _ _ _ _ rfl
  obtain ⟨ri1, hri1, hm1⟩ := hv
  obtain ⟨ri2, hri2, hm2⟩ := hspk
  obtain rfl := eventLoggedAt_unique hri hri1
  obtain rfl := eventLoggedAt_unique hri hri2
  have hvotes := hV _ hm1
  have hspk' := hU _ hm2
  obtain ⟨u1, r1, q1, D1, j1, he1, hn1, hj1⟩ := hva
  obtain ⟨u2, r2, q2, D2, j2, he2, hn2, hj2⟩ := hvb
  have hu1 := (encp_inj he1).1
  have hu2 := (encp_inj he2).1
  subst hvotes hspk'
  rw [Trace.erase_prefix] at hjt hjp hs1 hs2 hj1 hj2
  refine ⟨jt, jp, pub "BB", u1, hn1, u2, hn2, Ha, Hb, D1, D2, pk(ka), hnka, pk(kb), hnkb,
    j1, j2, s1, s2, (actionAt_prefix hjt).2, (actionAt_prefix hjp).2, ?_, (actionAt_prefix hj1).2,
    (actionAt_prefix hj2).2, hne, rfl, (actionAt_prefix hs1).2, (actionAt_prefix hs2).2⟩
  rw [← hu1, ← hu2]
  all_goals first | rfl | exact union_comm _ _

/-- **`EligVerif_7`**, proven with Bob DyLean's methodology: the auditor's step read the two
    ballots under the board's device keys of two different voters; they encrypt the votes that the
    voters sent, which are the tallied votes. -/
theorem EligVerif_7_proof : EligVerif_7 := by
  intro tr h _ _ A a votes spkDSG sk xa ra xb rb ⟨hspk, hv, hver⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hel⟩ := act_inv hinv hver
  obtain ⟨hV, ka, kb, Ha, Hb, hne, hva, hvb, hnka, hnkb, ⟨s1, hs1⟩, ⟨s2, hs2⟩, hU, ⟨jt, hjt⟩, ⟨jp, hjp⟩⟩ :=
    hel _ _ _ _ _ _ rfl
  obtain ⟨ri1, hri1, hm1⟩ := hv
  obtain ⟨ri2, hri2, hm2⟩ := hspk
  obtain rfl := eventLoggedAt_unique hri hri1
  obtain rfl := eventLoggedAt_unique hri hri2
  have hvotes := hV _ hm1
  have hspk' := hU _ hm2
  obtain ⟨u1, r1, q1, D1, j1, he1, hn1, hj1⟩ := hva
  obtain ⟨u2, r2, q2, D2, j2, he2, hn2, hj2⟩ := hvb
  have hu1 := (encp_inj he1).1
  have hu2 := (encp_inj he2).1
  subst hvotes hspk'
  rw [Trace.erase_prefix] at hjt hjp hs1 hs2 hj1 hj2
  refine ⟨jt, jp, pub "BB", u1, hn1, u2, hn2, Ha, Hb, D1, D2, pk(ka), hnka, pk(kb), hnkb,
    j1, j2, s1, s2, (actionAt_prefix hjt).2, (actionAt_prefix hjp).2, ?_, (actionAt_prefix hj1).2,
    (actionAt_prefix hj2).2, hne, rfl, (actionAt_prefix hs1).2, (actionAt_prefix hs2).2⟩
  rw [← hu1, ← hu2]
  all_goals first | rfl | exact union_comm _ _

/-- **`EligVerif_8`**, proven with Bob DyLean's methodology: the auditor's step read the two
    ballots under the board's device keys of two different voters; they encrypt the votes that the
    voters sent, which are the tallied votes. -/
theorem EligVerif_8_proof : EligVerif_8 := by
  intro tr h _ _ A a votes spkDSG sk xa ra xb rb ⟨hspk, hv, hver⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hel⟩ := act_inv hinv hver
  obtain ⟨hV, ka, kb, Ha, Hb, hne, hva, hvb, hnka, hnkb, ⟨s1, hs1⟩, ⟨s2, hs2⟩, hU, ⟨jt, hjt⟩, ⟨jp, hjp⟩⟩ :=
    hel _ _ _ _ _ _ rfl
  obtain ⟨ri1, hri1, hm1⟩ := hv
  obtain ⟨ri2, hri2, hm2⟩ := hspk
  obtain rfl := eventLoggedAt_unique hri hri1
  obtain rfl := eventLoggedAt_unique hri hri2
  have hvotes := hV _ hm1
  have hspk' := hU _ hm2
  obtain ⟨u1, r1, q1, D1, j1, he1, hn1, hj1⟩ := hva
  obtain ⟨u2, r2, q2, D2, j2, he2, hn2, hj2⟩ := hvb
  have hu1 := (encp_inj he1).1
  have hu2 := (encp_inj he2).1
  subst hvotes hspk'
  rw [Trace.erase_prefix] at hjt hjp hs1 hs2 hj1 hj2
  refine ⟨jt, jp, pub "BB", u1, hn1, u2, hn2, Ha, Hb, D1, D2, pk(ka), hnka, pk(kb), hnkb,
    j1, j2, s1, s2, (actionAt_prefix hjt).2, (actionAt_prefix hjp).2, ?_, (actionAt_prefix hj1).2,
    (actionAt_prefix hj2).2, hne, rfl, (actionAt_prefix hs1).2, (actionAt_prefix hs2).2⟩
  rw [← hu1, ← hu2]
  all_goals first | rfl | exact union_comm _ _

end aletheaD_vot_ShHh


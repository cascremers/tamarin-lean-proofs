/-
  Beyond Tamarin (improvement item 20, D268): the proof below, copied unchanged from
  `Distribution/examples/features/auto_sources/tamarin_repo/sapic/NSL/nsl_no_as_untagged/Proofs.lean` except for this comment and the import, checked against
  `examples/features/auto-sources/tamarin-repo/sapic/NSL/nsl-no_as-untagged-without-SL.spthy`, which is `examples/features/auto-sources/tamarin-repo/sapic/NSL/nsl-no_as-untagged.spthy` without its sources lemma.
  Tamarin does not decide `secrecy` of this theory within the corpus's limits (60 s, 4 GB;
  `results/replay.tsv` status `tamarin-timeout`): without the sources lemma its backward search
  meets partial deconstructions that it cannot close (the theory is an input of Tamarin's
  `--auto-sources` tests). The translator omits sources lemmas (they mention `KU`), so the Lean
  theories differ only in that lemma's text, and the proof never used it: invariants on labels
  and stored facts do the work of a sources lemma. Listed in the historical `beyond.tsv` inventory; coverage
  counts in-scope lemmas only (D80).

  The sibling's comment follows.
-/
/-
  Design document §16 (D70): the lemma `secrecy` of
  `examples/features/auto-sources/tamarin-repo/sapic/NSL/nsl-no_as-untagged.spthy` (SAPIC's
  Needham-Schroeder-Lowe without tags and without a key server), proven with Bob DyLean's
  methodology, without hypotheses.

  The agents have no names: an initiator `A` accepts any `pk(xB)` from the network as its peer's
  key, and `A`'s session key `k` is secret only if `xB` is the key of an honest responder (one with
  an event `HonestB(pk(xB))`). So `k`'s label depends on the peer key, and whether `xB` is honest is
  not known from `σ` alone. The label of `k` reads it from the trace, at a fixed position: a fresh
  value `xB = freshAt p` is an honest responder's key iff the entry at `p + 2` (the first
  conclusion of the step that generated it, after its event at `p + 1`) is `State_211(xB)`
  (`keyLab`). Entries below a trace's length stay as they are, so the label is monotone; `A`'s
  states record that the position `p + 2` of its peer key is already in the trace once `A` uses
  it (`Dec`). With an honest peer, `stored_inv` reads `xB`'s label off `State_211(xB)`'s invariant,
  and the origin lemma of `State_211` (D82) places the honest responder's key at `p + 2`.

  Honest keys (of `A` and `B`) have one usage; their encryption predicate says that an honest
  encryption that is not publishable is message 3, `<nb, k>` with a fresh `k`. Messages 1 and 2
  (`<na, pk(skA)>`, `<na, nb, pk(skB)>`) have a public key, resp. a pair, in second position, and
  are publishable (nonces are public: only `k` is secret).
-/
import Distribution.examples.features.auto_sources.tamarin_repo.sapic.NSL.nsl_no_as_untagged_without_SL.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace NeedhamSchroeder

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the encryption predicate -/

/-- The usage of the agents' keys. -/
def keyUsage : Usage := { type := "SapicNSLKey", tag := "", data := none }

/-- **The label of a responder key `x`**: corrupt unless `x` is a fresh value `freshAt p` whose
    step stored `State_211(x)` (an honest responder's key) at `p + 2`. Once the trace has the entry
    at `p + 2`, it stays, so the label is monotone; before, it is not corrupt. -/
def keyLab (x : Bytes) : Label where
  IsCorrupt tr := ∀ p, x = freshAt p → p + 2 < tr.length ∧
    (tr.at? (p + 2) : Option (StE Fact)) ≠ some ⟨LFact.user (Fact.State_211 x)⟩
  isCorrupt_mono tr1 tr2 hle h p hp := by
    obtain ⟨hl, hne⟩ := h p hp
    exact ⟨Nat.lt_of_lt_of_le hl (Trace.length.mono tr1 tr2 hle), by rw [at?_of_le hle hl]; exact hne⟩

instance preds : AppPreds where
  encPred u m _ := u = keyUsage → ∃ a k, m = ⟪a, k⟫ ∧ isFresh k = true
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- An initiator's key: secret. -/
def skAOk (sk : Bytes) (tr : ProofTrace) : Prop :=
  sk.Invariant tr ∧ sk.label tr = Label.secret ∧ sk.HasUsage keyUsage tr

/-- A responder's key: labelled `keyLab` of itself. -/
def skBOk (sk : Bytes) (tr : ProofTrace) : Prop :=
  sk.Invariant tr ∧ sk.label tr = keyLab sk ∧ sk.HasUsage keyUsage tr

/-- If `x` is a fresh value, the trace has the entry `n` positions after it. -/
def Dec (n : Nat) (x : Bytes) (tr : ProofTrace) : Prop := ∀ p, x = freshAt p → p + n < tr.length

/-- An initiator's peer key, with its position `p + 2` in the trace. -/
def peerOk (xB : Bytes) (tr : ProofTrace) : Prop := xB.Invariant tr ∧ Dec 2 xB tr

/-- An initiator's session key `k` for the peer key `xB`. -/
def keyOk (k xB : Bytes) (tr : ProofTrace) : Prop := k.Invariant tr ∧ k.label tr = keyLab xB

theorem dec_later {n : Nat} {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : Dec n x tr1) :
    Dec n x tr2 :=
  fun p hp => Nat.lt_of_lt_of_le (h p hp) (Trace.length.mono tr1 tr2 hle)

theorem inv_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Invariant tr1) : x.Invariant tr2 :=
  Bytes.Invariant.mono_fast _ _ _ hle h

theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 :=
  Bytes.Publishable.mono_fast _ _ _ hle h

theorem peerOk_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : peerOk x tr1) : peerOk x tr2 :=
  ⟨inv_later hle h.1, dec_later hle h.2⟩

theorem keyOk_later {k x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyOk k x tr1) : keyOk k x tr2 :=
  ⟨inv_later hle h.1, by rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant k tr1 h.1)]; exact h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_111 sk | .State_1111 sk | .State_11111 sk | .Semistate_111111 sk | .State_111111 sk => skAOk sk tr
    | .State_1111111 sk xB => skAOk sk tr ∧ xB.Invariant tr ∧ Dec 1 xB tr
    | .State_11111111 na sk xB | .State_111111111 na sk xB | .State_1111111111 na sk xB =>
        skAOk sk tr ∧ peerOk xB tr ∧ na.Publishable tr
    | .State_11111111111 _ _ xB xNb | .State_111111111111 _ _ xB xNb => peerOk xB tr ∧ xNb.Publishable tr
    | .State_1111111111111 _ k _ xB xNb => peerOk xB tr ∧ xNb.Publishable tr ∧ keyOk k xB tr ∧ isFresh k = true
    | .State_11111111111111 _ k _ xB _ => keyOk k xB tr
    | .State_211 sk | .State_2111 sk | .State_21111 sk | .Semistate_211111 sk | .State_211111 sk => skBOk sk tr
    | .State_2111111 sk xA xNa | .State_21111111 sk xA xNa =>
        sk.Invariant tr ∧ xA.Invariant tr ∧ xNa.Publishable tr
    | .State_211111111 nb sk xA xNa | .State_2111111111 nb sk xA xNa =>
        sk.Invariant tr ∧ xA.Invariant tr ∧ xNa.Publishable tr ∧ nb.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | State_111 sk => exact lift3 hle h
    | State_1111 sk => exact lift3 hle h
    | State_11111 sk => exact lift3 hle h
    | Semistate_111111 sk => exact lift3 hle h
    | State_111111 sk => exact lift3 hle h
    | State_1111111 sk xB => exact ⟨lift3 hle h.1, inv_later hle h.2.1, dec_later hle h.2.2⟩
    | State_11111111 na sk xB => exact ⟨lift3 hle h.1, peerOk_later hle h.2.1, pub_later hle h.2.2⟩
    | State_111111111 na sk xB => exact ⟨lift3 hle h.1, peerOk_later hle h.2.1, pub_later hle h.2.2⟩
    | State_1111111111 na sk xB => exact ⟨lift3 hle h.1, peerOk_later hle h.2.1, pub_later hle h.2.2⟩
    | State_11111111111 _ _ xB xNb => exact ⟨peerOk_later hle h.1, pub_later hle h.2⟩
    | State_111111111111 _ _ xB xNb => exact ⟨peerOk_later hle h.1, pub_later hle h.2⟩
    | State_1111111111111 _ k _ xB xNb =>
      exact ⟨peerOk_later hle h.1, pub_later hle h.2.1, keyOk_later hle h.2.2.1, h.2.2.2⟩
    | State_11111111111111 _ k _ xB _ => exact keyOk_later hle h
    | State_211 sk => exact lift3 hle h
    | State_2111 sk => exact lift3 hle h
    | State_21111 sk => exact lift3 hle h
    | Semistate_211111 sk => exact lift3 hle h
    | State_211111 sk => exact lift3 hle h
    | State_2111111 sk xA xNa => exact ⟨inv_later hle h.1, inv_later hle h.2.1, pub_later hle h.2.2⟩
    | State_21111111 sk xA xNa => exact ⟨inv_later hle h.1, inv_later hle h.2.1, pub_later hle h.2.2⟩
    | State_211111111 nb sk xA xNa =>
      exact ⟨inv_later hle h.1, inv_later hle h.2.1, pub_later hle h.2.2.1, pub_later hle h.2.2.2⟩
    | State_2111111111 nb sk xA xNa =>
      exact ⟨inv_later hle h.1, inv_later hle h.2.1, pub_later hle h.2.2.1, pub_later hle h.2.2.2⟩
    | _ => trivial

/-- `SessionA(pk(skA), pk(xB), k)`: `k` has the label of the peer key `xB`. `HonestB(pk(x))`:
    `State_211(x)` is stored. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SessionA _ b k => ∃ x, b = node "pk" [x] ∧ keyOk k x tr
    | .HonestB y => ∃ x, y = node "pk" [x] ∧ Stored tr.erase (Fact.State_211 x)
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

-- origin and uniqueness lemmas, and the stored premises of rule steps (D82)
#tamarin_origin_kit

/-! ## Messages -/

theorem ea (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)

/-- What a received encryption under an agent's key gives: the encryption predicate of the
    agents' keys, or a publishable message. -/
theorem recv {m k : Bytes} {tr : ProofTrace} (h : (node "aenc" [m, node "pk" [k]]).Publishable tr)
    (hku : k.HasUsage keyUsage tr) :
    m.Invariant tr ∧ (AppPreds.encPred keyUsage m tr ∨ m.Publishable tr) := by
  obtain ⟨hmi, he⟩ := aenc_inv h
  refine ⟨hmi, ?_⟩
  rcases he with ⟨hflow, hpred⟩ | hpm
  · rcases hku with hu | hu
    · rw [hu] at hpred; exact .inl hpred
    · exact .inr ⟨hmi, Label.canFlow_trans _ _ _ _ hflow hu⟩
  · exact .inr hpm

/-- A pair is no fresh atom. -/
theorem isFresh_pair {a b : Bytes} {rest : List Bytes} : isFresh (tuple sig (a :: b :: rest)) = false := by
  rw [tuple_cons sig_known rfl]; simp [isFresh, bytes_disjoint.rnd_node]

/-- Message 1, `<na, pk(y)>`, is not message 3: a public key is no fresh atom. -/
theorem not_enc_m1 {a y : Bytes} {tr : ProofTrace} (h : AppPreds.encPred keyUsage ⟪a, node "pk" [y]⟫ tr) :
    False := by
  obtain ⟨a', k, he, hk⟩ := h rfl
  have := tuple_inj sig_known rfl (by simp) he
  simp only [List.cons.injEq, and_true] at this
  rw [← this.2] at hk
  simp [isFresh, bytes_disjoint.rnd_node] at hk

/-- Message 2, `<na, nb, pk(y)>`, is not message 3: a pair is no fresh atom. -/
theorem not_enc_m2 {a b y : Bytes} {tr : ProofTrace}
    (h : AppPreds.encPred keyUsage ⟪a, b, node "pk" [y]⟫ tr) : False := by
  obtain ⟨a', k, he, hk⟩ := h rfl
  rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at he
  have h1 := (node_inj he).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 : tuple sig [b, node "pk" [y]] = k := h1.2
  rw [← h2, isFresh_pair] at hk
  cases hk

/-- **An honest peer**: if `keyLab xB` is not corrupt and the position `p + 2` of `xB = freshAt p`
    is in the trace, the entry there is `State_211(xB)`, whose invariant (`stored_inv`) gives
    `xB` the label `keyLab xB`. -/
theorem honest_peer {xB : Bytes} {tr : ProofTrace} (hinv : tr.Invariant) (hdec : Dec 2 xB tr)
    (hc : ¬ (keyLab xB).IsCorrupt tr.erase) : skBOk xB tr := by
  have hex : ∃ p, xB = freshAt p ∧
      (tr.erase.at? (p + 2) : Option (StE Fact)) = some ⟨LFact.user (Fact.State_211 xB)⟩ := by
    refine Classical.byContradiction fun hne => hc fun p hp => ⟨?_, fun he => hne ⟨p, hp, he⟩⟩
    rw [Trace.length_erase]; exact hdec p hp
  obtain ⟨p, -, hat⟩ := hex
  exact lift3 (Trace.prefix_le tr (p + 2)) (stored_inv hinv hat)

/-! ## The rules keep the invariant -/

abbrev L0 (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage :=
  fun _ _ => (fun _ => Label.pub, Usage.nothing)

theorem lt_of_logged {tr : ProofTrace} {tr' : ProofTrace} {ri : RuleInstance Action}
    (h : tr'.erase.EventLoggedAt ri tr.length) : tr.length < tr'.length := by
  have := Trace.lt_length_of_eventLoggedAt _ _ _ h
  rwa [Trace.length_erase] at this

theorem fresh_pub {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩

theorem init_ok : RuleInvF Init_ (L0 _) := RuleInv.toF ⟨by rule_triv Init_⟩
theorem par_ok : RuleInvF Par_ (L0 _) := RuleInv.toF ⟨by rule_triv Par_⟩
theorem rep01_ok : RuleInvF Rep_0_1 (L0 _) := RuleInv.toF ⟨by rule_triv Rep_0_1⟩
theorem rep11_ok : RuleInvF Rep_1_1 (L0 _) := RuleInv.toF ⟨by rule_triv Rep_1_1⟩
theorem zeroA_ok : RuleInvF Zero_111111111111111 (L0 _) := RuleInv.toF ⟨by rule_triv Zero_111111111111111⟩
theorem rep02_ok : RuleInvF Rep_0_2 (L0 _) := RuleInv.toF ⟨by rule_triv Rep_0_2⟩
theorem rep12_ok : RuleInvF Rep_1_2 (L0 _) := RuleInv.toF ⟨by rule_triv Rep_1_2⟩
theorem inB3_ok : RuleInvF in_aenc_Nb_xk_pkskB_21111111111 (L0 _) :=
  RuleInv.toF ⟨by rule_triv in_aenc_Nb_xk_pkskB_21111111111⟩
theorem sessB_ok : RuleInvF event_SessionBpkxA_pkskB_xk_211111111111 (L0 _) :=
  RuleInv.toF ⟨by rule_triv event_SessionBpkxA_pkskB_xk_211111111111⟩
theorem zeroB_ok : RuleInvF Zero_2111111111111 (L0 _) := RuleInv.toF ⟨by rule_triv Zero_2111111111111⟩

/-! ### The initiator -/

theorem newSkA_ok : RuleInv new_skA_11 (fun _ _ => (fun _ => Label.secret, keyUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, new_skA_11, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [new_skA_11]⟩⟩
  rule_concs new_skA_11
  exact lift3 hle (hfr 0 (by decide))⟩

theorem honestA_ok : RuleInv event_HonestApkskA_111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skAOk σ.skA tr := hprems (Prem.linear (LFact.user (Fact.State_111 σ.skA))) (by simp [event_HonestApkskA_111])
  refine ⟨by simp [eventInv_mkInstance, event_HonestApkskA_111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [event_HonestApkskA_111]⟩⟩
  rule_concs event_HonestApkskA_111
  exact lift3 hle h1⟩

theorem outPkA_ok : RuleInv out_pkskA_1111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skAOk σ.skA tr := hprems (Prem.linear (LFact.user (Fact.State_1111 σ.skA))) (by simp [out_pkskA_1111])
  refine ⟨by simp [eventInv_mkInstance, out_pkskA_1111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs out_pkskA_1111
    exact lift3 hle h1
  · intro m hm
    simp only [out_pkskA_1111, List.mem_singleton] at hm
    subst hm
    rw [ep]
    exact pk_publishable (lift3 hle h1).1⟩

theorem rep0A_ok : RuleInv Rep_0_11111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skAOk σ.skA tr := hprems (Prem.linear (LFact.user (Fact.State_11111 σ.skA))) (by simp [Rep_0_11111])
  refine ⟨by simp [eventInv_mkInstance, Rep_0_11111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Rep_0_11111]⟩⟩
  rule_concs Rep_0_11111
  exact lift3 hle h1⟩

theorem rep1A_ok : RuleInv Rep_1_11111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skAOk σ.skA tr :=
    hprems (Prem.persistent (LFact.user (Fact.Semistate_111111 σ.skA))) (by simp [Rep_1_11111])
  refine ⟨by simp [eventInv_mkInstance, Rep_1_11111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Rep_1_11111]⟩⟩
  rule_concs Rep_1_11111
  exact lift3 hle h1⟩

/-- `A` receives its peer key `pk(xB)`: `xB` is in the trace, so its position `p + 1` is too once
    the event is logged. -/
theorem inPk_ok : RuleInvF in_pkxB_111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 : skAOk σ.skA tr := hprems (Prem.linear (LFact.user (Fact.State_111111 σ.skA))) (by simp [in_pkxB_111111])
  have h2 := hprems (Prem.linear (LFact.In pk(σ.xB))) (by simp [in_pkxB_111111])
  simp only [Prem.fact, stateInv_In, ep] at h2
  have hxi : σ.xB.Invariant tr := ((node_Invariant "pk" [σ.xB] tr).1 h2.1).1 σ.xB (by simp)
  refine ⟨by simp [eventInv_mkInstance, in_pkxB_111111, ActInv.inv], fun tr' hle _ hlog =>
    ⟨?_, by simp [in_pkxB_111111]⟩⟩
  have hlt := lt_of_logged hlog
  rule_concs in_pkxB_111111
  refine ⟨lift3 hle h1, inv_later hle hxi, fun p hp => ?_⟩
  have := freshAt_wellFormed (hp ▸ Bytes.wellFormed_of_invariant _ _ hxi)
  omega⟩

/-- `A`'s nonce: public. Its event comes after the peer key's position `p + 1`. -/
theorem newNa_ok : RuleInvF new_Na_1111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 : skAOk σ.skA tr ∧ σ.xB.Invariant tr ∧ Dec 1 σ.xB tr :=
    hprems (Prem.linear (LFact.user (Fact.State_1111111 σ.skA σ.xB))) (by simp [new_Na_1111111])
  refine ⟨by simp [eventInv_mkInstance, new_Na_1111111, ActInv.inv], fun tr' hle _ hlog =>
    ⟨?_, by simp [new_Na_1111111]⟩⟩
  have hlt := lt_of_logged hlog
  obtain ⟨hni, hnl, -⟩ := lift3 hle (hfr 0 (by decide))
  rule_concs new_Na_1111111
  refine ⟨lift3 hle h1.1, ⟨inv_later hle h1.2.1, fun p hp => ?_⟩, fresh_pub hni hnl⟩
  have := h1.2.2 p hp
  omega⟩

theorem outI1_ok : RuleInv event_OUT_I_1aenc_Na_pkskA_pkxB_11111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skAOk σ.skA tr ∧ peerOk σ.xB tr ∧ σ.Na.Publishable tr :=
    hprems (Prem.linear (LFact.user (Fact.State_11111111 σ.Na σ.skA σ.xB)))
      (by simp [event_OUT_I_1aenc_Na_pkskA_pkxB_11111111])
  refine ⟨by simp [eventInv_mkInstance, event_OUT_I_1aenc_Na_pkskA_pkxB_11111111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [event_OUT_I_1aenc_Na_pkskA_pkxB_11111111]⟩⟩
  rule_concs event_OUT_I_1aenc_Na_pkskA_pkxB_11111111
  exact ⟨lift3 hle h1.1, peerOk_later hle h1.2.1, pub_later hle h1.2.2⟩⟩

/-- Message 1, `aenc(<na, pk(skA)>, pk(xB))`: publishable. -/
theorem m1_ok : RuleInv out_aenc_Na_pkskA_pkxB_111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skAOk σ.skA tr ∧ peerOk σ.xB tr ∧ σ.Na.Publishable tr :=
    hprems (Prem.linear (LFact.user (Fact.State_111111111 σ.Na σ.skA σ.xB)))
      (by simp [out_aenc_Na_pkskA_pkxB_111111111])
  refine ⟨by simp [eventInv_mkInstance, out_aenc_Na_pkskA_pkxB_111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs out_aenc_Na_pkskA_pkxB_111111111
    exact ⟨lift3 hle h1.1, peerOk_later hle h1.2.1, pub_later hle h1.2.2⟩
  · intro o ho
    simp only [out_aenc_Na_pkskA_pkxB_111111111, List.mem_singleton] at ho
    subst ho
    simp only [ea, ep]
    have hxi := inv_later hle h1.2.1.1
    have hm : ⟪σ.Na, node "pk" [σ.skA]⟫.Publishable tr' := tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_later hle h1.2.2, pk_publishable (lift3 hle h1.1).1⟩)
    exact aenc_publishable hm.1 hxi (Bytes.wellFormed_of_invariant _ _ hxi) (.inr hm)⟩

/-- `A` receives message 2: its `nb` is publishable (message 2 is no message 3). -/
theorem inA2_ok : RuleInv in_aenc_Na_xNb_pkxB_pkskA_1111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skAOk σ.skA tr ∧ peerOk σ.xB tr ∧ σ.Na.Publishable tr :=
    hprems (Prem.linear (LFact.user (Fact.State_1111111111 σ.Na σ.skA σ.xB)))
      (by simp [in_aenc_Na_xNb_pkxB_pkskA_1111111111])
  have h2 := hprems (Prem.linear (LFact.In aenc(⟪σ.Na, σ.xNb, pk(σ.xB)⟫, pk(σ.skA))))
    (by simp [in_aenc_Na_xNb_pkxB_pkskA_1111111111])
  simp only [Prem.fact, stateInv_In, ea, ep] at h2
  obtain ⟨-, hm⟩ := recv h2 h1.1.2.2
  have hnb : σ.xNb.Publishable tr := by
    rcases hm with hp | hpm
    · exact (not_enc_m2 hp).elim
    · exact tuple_args_publishable sig_known rfl hpm (by simp) σ.xNb (by simp)
  refine ⟨by simp [eventInv_mkInstance, in_aenc_Na_xNb_pkxB_pkskA_1111111111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [in_aenc_Na_xNb_pkxB_pkskA_1111111111]⟩⟩
  rule_concs in_aenc_Na_xNb_pkxB_pkskA_1111111111
  exact ⟨peerOk_later hle h1.2.1, pub_later hle hnb⟩⟩

theorem inI2_ok : RuleInv event_IN_I_2_nrxNb_aenc_Na_xNb_pkxB_pkskA_11111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : peerOk σ.xB tr ∧ σ.xNb.Publishable tr :=
    hprems (Prem.linear (LFact.user (Fact.State_11111111111 σ.Na σ.skA σ.xB σ.xNb)))
      (by simp [event_IN_I_2_nrxNb_aenc_Na_xNb_pkxB_pkskA_11111111111])
  refine ⟨by simp [eventInv_mkInstance, event_IN_I_2_nrxNb_aenc_Na_xNb_pkxB_pkskA_11111111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [event_IN_I_2_nrxNb_aenc_Na_xNb_pkxB_pkskA_11111111111]⟩⟩
  rule_concs event_IN_I_2_nrxNb_aenc_Na_xNb_pkxB_pkskA_11111111111
  exact ⟨peerOk_later hle h1.1, pub_later hle h1.2⟩⟩

/-- `A`'s session key: the label of its peer key `xB`. -/
theorem newK_ok : RuleInvF new_k_111111111111 (fun σ _ => (fun _ => keyLab σ.xB, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 : peerOk σ.xB tr ∧ σ.xNb.Publishable tr :=
    hprems (Prem.linear (LFact.user (Fact.State_111111111111 σ.Na σ.skA σ.xB σ.xNb))) (by simp [new_k_111111111111])
  refine ⟨by simp [eventInv_mkInstance, new_k_111111111111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [new_k_111111111111]⟩⟩
  obtain ⟨hki, hkl, -⟩ := lift3 hle (hfr 0 (by decide))
  rule_concs new_k_111111111111
  exact ⟨peerOk_later hle h1.1, pub_later hle h1.2, ⟨hki, hkl⟩, (hfresh 0 (by decide)).1⟩⟩

/-- **Message 3, `aenc(<nb, k>, pk(xB))`**: publishable if `xB` is no honest responder's key (then
    `k`'s label is corrupt); otherwise `xB`'s label is `k`'s (read off `State_211(xB)` at the
    position `p + 2` of `xB`), and `<nb, k>` is message 3 of the encryption predicate. -/
theorem m3_ok : RuleInv out_aenc_xNb_k_pkxB_1111111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : peerOk σ.xB tr ∧ σ.xNb.Publishable tr ∧ keyOk σ.k σ.xB tr ∧ isFresh σ.k = true :=
    hprems (Prem.linear (LFact.user (Fact.State_1111111111111 σ.Na σ.k σ.skA σ.xB σ.xNb)))
      (by simp [out_aenc_xNb_k_pkxB_1111111111111])
  refine ⟨by simp [eventInv_mkInstance, out_aenc_xNb_k_pkxB_1111111111111, ActInv.inv], fun tr' hle hinv' _ =>
    ⟨?_, ?_⟩⟩
  · rule_concs out_aenc_xNb_k_pkxB_1111111111111
    exact keyOk_later hle h1.2.2.1
  · intro o ho
    simp only [out_aenc_xNb_k_pkxB_1111111111111, List.mem_singleton] at ho
    subst ho
    simp only [ea, ep]
    obtain ⟨hxi, hdec⟩ := peerOk_later hle h1.1
    have hnb := pub_later hle h1.2.1
    obtain ⟨hki, hkl⟩ := keyOk_later hle h1.2.2.1
    have hmi : ⟪σ.xNb, σ.k⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hnb.1, hki⟩)
    refine aenc_publishable hmi hxi (Bytes.wellFormed_of_invariant _ _ hxi) ?_
    by_cases hc : (keyLab σ.xB).IsCorrupt tr'.erase
    · right
      refine tuple_publishable sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hnb, hki, by rw [hkl]; exact fun trL hleL _ => (keyLab σ.xB).isCorrupt_mono _ _ hleL hc⟩
    · left
      obtain ⟨-, hxl, -⟩ := honest_peer hinv' hdec hc
      refine ⟨?_, fun _ => ⟨σ.xNb, σ.k, rfl, h1.2.2.2⟩⟩
      rw [hxl]
      refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨publishable_canFlow hnb _, by rw [hkl]; exact Label.canFlow_refl _ _⟩⟩

theorem sessA_ok : RuleInv event_SessionApkskA_pkxB_k_11111111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : keyOk σ.k σ.xB tr :=
    hprems (Prem.linear (LFact.user (Fact.State_11111111111111 σ.Na σ.k σ.skA σ.xB σ.xNb)))
      (by simp [event_SessionApkskA_pkxB_k_11111111111111])
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [event_SessionApkskA_pkxB_k_11111111111111]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [event_SessionApkskA_pkxB_k_11111111111111, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact ⟨σ.xB, ep _, h1⟩
  · rule_concs event_SessionApkskA_pkxB_k_11111111111111
    all_goals trivial⟩

/-! ### The responder -/

theorem newSkB_ok : RuleInv new_skB_21 (fun _ _ => (fun b => keyLab b, keyUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, new_skB_21, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [new_skB_21]⟩⟩
  rule_concs new_skB_21
  exact lift3 hle (hfr 0 (by decide))⟩

/-- `HonestB(pk(skB))`: `State_211(skB)` is stored (`RuleInvP`, D81). -/
theorem honestB_ok : RuleInvP event_HonestBpkskB_211 (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h1 : skBOk σ.skB tr := hprems (Prem.linear (LFact.user (Fact.State_211 σ.skB))) (by simp [event_HonestBpkskB_211])
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [event_HonestBpkskB_211]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [event_HonestBpkskB_211, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact ⟨σ.skB, ep _, event_HonestBpkskB_211.storedPrem_0 hlen hst⟩
  · rule_concs event_HonestBpkskB_211
    exact lift3 hle h1⟩

theorem outPkB_ok : RuleInv out_pkskB_2111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skBOk σ.skB tr := hprems (Prem.linear (LFact.user (Fact.State_2111 σ.skB))) (by simp [out_pkskB_2111])
  refine ⟨by simp [eventInv_mkInstance, out_pkskB_2111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs out_pkskB_2111
    exact lift3 hle h1
  · intro m hm
    simp only [out_pkskB_2111, List.mem_singleton] at hm
    subst hm
    rw [ep]
    exact pk_publishable (lift3 hle h1).1⟩

theorem rep0B_ok : RuleInv Rep_0_21111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skBOk σ.skB tr := hprems (Prem.linear (LFact.user (Fact.State_21111 σ.skB))) (by simp [Rep_0_21111])
  refine ⟨by simp [eventInv_mkInstance, Rep_0_21111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Rep_0_21111]⟩⟩
  rule_concs Rep_0_21111
  exact lift3 hle h1⟩

theorem rep1B_ok : RuleInv Rep_1_21111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skBOk σ.skB tr :=
    hprems (Prem.persistent (LFact.user (Fact.Semistate_211111 σ.skB))) (by simp [Rep_1_21111])
  refine ⟨by simp [eventInv_mkInstance, Rep_1_21111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Rep_1_21111]⟩⟩
  rule_concs Rep_1_21111
  exact lift3 hle h1⟩

/-- `B` receives message 1: its `na` and `pk(xA)` are publishable (message 1 is no message 3). -/
theorem inB1_ok : RuleInv in_aenc_xNa_pkxA_pkskB_211111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skBOk σ.skB tr :=
    hprems (Prem.linear (LFact.user (Fact.State_211111 σ.skB))) (by simp [in_aenc_xNa_pkxA_pkskB_211111])
  have h2 := hprems (Prem.linear (LFact.In aenc(⟪σ.xNa, pk(σ.xA)⟫, pk(σ.skB))))
    (by simp [in_aenc_xNa_pkxA_pkskB_211111])
  simp only [Prem.fact, stateInv_In, ea, ep] at h2
  obtain ⟨-, hm⟩ := recv h2 h1.2.2
  have hpm : ⟪σ.xNa, node "pk" [σ.xA]⟫.Publishable tr := by
    rcases hm with hp | hpm
    · exact (not_enc_m1 hp).elim
    · exact hpm
  have hna := tuple_args_publishable sig_known rfl hpm (by simp) σ.xNa (by simp)
  have hpk := tuple_args_publishable sig_known rfl hpm (by simp) (node "pk" [σ.xA]) (by simp)
  have hxa : σ.xA.Invariant tr := ((node_Invariant "pk" [σ.xA] tr).1 hpk.1).1 σ.xA (by simp)
  refine ⟨by simp [eventInv_mkInstance, in_aenc_xNa_pkxA_pkskB_211111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [in_aenc_xNa_pkxA_pkskB_211111]⟩⟩
  rule_concs in_aenc_xNa_pkxA_pkskB_211111
  exact ⟨inv_later hle h1.1, inv_later hle hxa, pub_later hle hna⟩⟩

theorem inR1_ok : RuleInv event_IN_R_1_nixNa_aenc_xNa_pkxA_pkskB_2111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : σ.skB.Invariant tr ∧ σ.xA.Invariant tr ∧ σ.xNa.Publishable tr :=
    hprems (Prem.linear (LFact.user (Fact.State_2111111 σ.skB σ.xA σ.xNa)))
      (by simp [event_IN_R_1_nixNa_aenc_xNa_pkxA_pkskB_2111111])
  refine ⟨by simp [eventInv_mkInstance, event_IN_R_1_nixNa_aenc_xNa_pkxA_pkskB_2111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [event_IN_R_1_nixNa_aenc_xNa_pkxA_pkskB_2111111]⟩⟩
  rule_concs event_IN_R_1_nixNa_aenc_xNa_pkxA_pkskB_2111111
  exact ⟨inv_later hle h1.1, inv_later hle h1.2.1, pub_later hle h1.2.2⟩⟩

theorem newNb_ok : RuleInv new_Nb_21111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 : σ.skB.Invariant tr ∧ σ.xA.Invariant tr ∧ σ.xNa.Publishable tr :=
    hprems (Prem.linear (LFact.user (Fact.State_21111111 σ.skB σ.xA σ.xNa))) (by simp [new_Nb_21111111])
  refine ⟨by simp [eventInv_mkInstance, new_Nb_21111111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [new_Nb_21111111]⟩⟩
  obtain ⟨hni, hnl, -⟩ := lift3 hle (hfr 0 (by decide))
  rule_concs new_Nb_21111111
  exact ⟨inv_later hle h1.1, inv_later hle h1.2.1, pub_later hle h1.2.2, fresh_pub hni hnl⟩⟩

theorem outR1_ok : RuleInv event_OUT_R_1aenc_xNa_Nb_pkskB_pkxA_211111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : σ.skB.Invariant tr ∧ σ.xA.Invariant tr ∧ σ.xNa.Publishable tr ∧ σ.Nb.Publishable tr :=
    hprems (Prem.linear (LFact.user (Fact.State_211111111 σ.Nb σ.skB σ.xA σ.xNa)))
      (by simp [event_OUT_R_1aenc_xNa_Nb_pkskB_pkxA_211111111])
  refine ⟨by simp [eventInv_mkInstance, event_OUT_R_1aenc_xNa_Nb_pkskB_pkxA_211111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [event_OUT_R_1aenc_xNa_Nb_pkskB_pkxA_211111111]⟩⟩
  rule_concs event_OUT_R_1aenc_xNa_Nb_pkskB_pkxA_211111111
  exact ⟨inv_later hle h1.1, inv_later hle h1.2.1, pub_later hle h1.2.2.1, pub_later hle h1.2.2.2⟩⟩

/-- Message 2, `aenc(<na, nb, pk(skB)>, pk(xA))`: publishable. -/
theorem m2_ok : RuleInv out_aenc_xNa_Nb_pkskB_pkxA_2111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : σ.skB.Invariant tr ∧ σ.xA.Invariant tr ∧ σ.xNa.Publishable tr ∧ σ.Nb.Publishable tr :=
    hprems (Prem.linear (LFact.user (Fact.State_2111111111 σ.Nb σ.skB σ.xA σ.xNa)))
      (by simp [out_aenc_xNa_Nb_pkskB_pkxA_2111111111])
  refine ⟨by simp [eventInv_mkInstance, out_aenc_xNa_Nb_pkskB_pkxA_2111111111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, ?_⟩⟩
  · rule_concs out_aenc_xNa_Nb_pkskB_pkxA_2111111111
    all_goals trivial
  · intro o ho
    simp only [out_aenc_xNa_Nb_pkskB_pkxA_2111111111, List.mem_singleton] at ho
    subst ho
    simp only [ea, ep]
    have hxa := inv_later hle h1.2.1
    have hm : ⟪σ.xNa, σ.Nb, node "pk" [σ.skB]⟫.Publishable tr' := tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_later hle h1.2.2.1, pub_later hle h1.2.2.2, pk_publishable (inv_later hle h1.1)⟩)
    exact aenc_publishable hm.1 hxa (Bytes.wellFormed_of_invariant _ _ hxa) (.inr hm)⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init_ok.toP⟩
  · exact ⟨_, par_ok.toP⟩
  · exact ⟨_, rep01_ok.toP⟩
  · exact ⟨_, rep11_ok.toP⟩
  · exact ⟨_, newSkA_ok.toP⟩
  · exact ⟨_, honestA_ok.toP⟩
  · exact ⟨_, outPkA_ok.toP⟩
  · exact ⟨_, rep0A_ok.toP⟩
  · exact ⟨_, rep1A_ok.toP⟩
  · exact ⟨_, inPk_ok.toP⟩
  · exact ⟨_, newNa_ok.toP⟩
  · exact ⟨_, outI1_ok.toP⟩
  · exact ⟨_, m1_ok.toP⟩
  · exact ⟨_, inA2_ok.toP⟩
  · exact ⟨_, inI2_ok.toP⟩
  · exact ⟨_, newK_ok.toP⟩
  · exact ⟨_, m3_ok.toP⟩
  · exact ⟨_, sessA_ok.toP⟩
  · exact ⟨_, zeroA_ok.toP⟩
  · exact ⟨_, rep02_ok.toP⟩
  · exact ⟨_, rep12_ok.toP⟩
  · exact ⟨_, newSkB_ok.toP⟩
  · exact ⟨_, honestB_ok⟩
  · exact ⟨_, outPkB_ok.toP⟩
  · exact ⟨_, rep0B_ok.toP⟩
  · exact ⟨_, rep1B_ok.toP⟩
  · exact ⟨_, inB1_ok.toP⟩
  · exact ⟨_, inR1_ok.toP⟩
  · exact ⟨_, newNb_ok.toP⟩
  · exact ⟨_, outR1_ok.toP⟩
  · exact ⟨_, m2_ok.toP⟩
  · exact ⟨_, inB3_ok.toP⟩
  · exact ⟨_, sessB_ok.toP⟩
  · exact ⟨_, zeroB_ok.toP⟩

/-! ## The lemma -/

/-- **`secrecy`**: `SessionA(pk(skA), pk(xB), k)` gives `k` the label of `xB`; `HonestB(pk(xB))`
    stores `State_211(xB)`, which the origin lemma places at the position `p + 2` of
    `xB = freshAt p`, so that label is never corrupt; and `K(k)` would make it corrupt. -/
theorem secrecy_proof : secrecy := by
  rintro tr h _ _ ⟨pka, pkb, k, t1, t2, hS, hK, -, ⟨i2, hB⟩⟩
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨-, -, -, x, hpkb, hki, hkl⟩ := act_inv hinv hS
  obtain ⟨-, -, -, x', hpkb', hst⟩ := act_inv hinv hB
  have hx : x' = x := by
    rw [hpkb] at hpkb'
    have := (node_inj hpkb').2
    simp only [List.cons.injEq, and_true] at this
    exact this.symm
  subst hx
  obtain ⟨hkj, hcj⟩ := known_corrupt hinv hK
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkj), ← label_trP (Bytes.wellFormed_of_invariant _ _ hki),
    hkl] at hcj
  obtain ⟨u, hu⟩ := Stored.later (prefix_erase_le trP i2) hst
  rw [hes_eq] at hu hcj
  obtain ⟨p, sg, hs, -, hpos, hxv⟩ := origin_State_211 hes (es_of_build_at trace_disjoint hu)
  have hxf : x' = freshAt p.length := by
    rw [← hxv]
    simp only [new_skB_21.skB]
    rfl
  obtain ⟨-, hne⟩ := hcj p.length hxf
  apply hne
  have hpos' : u = p.length + 2 := by simpa [new_skB_21] using hpos
  rw [← hpos']
  exact hu

end NeedhamSchroeder

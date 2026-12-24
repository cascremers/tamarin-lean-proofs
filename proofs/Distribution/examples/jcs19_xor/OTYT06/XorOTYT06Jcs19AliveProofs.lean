/-
  Design document §16: the lemma `alive_tag` of `examples/jcs19-xor/OTYT06.spthy` (the journal's model of
  the RFID protocol OTYT06: the reader answers a tag with `kp ⊕ k1`, its secret current key and the next
  one), proven with Bob DyLean's methodology, without hypotheses, with one-time pads (design
  document §16, D87).

  The reader's keys (the key of `Setup` and the fresh `k1` of each `reader2` step) are pads of one group,
  with the secret label: a sum of two of them, `kp ⊕ k1`, holds an even number of pads, and is
  publishable; the attacker learns sums of keys, never a key. The reader's check `h(kp ⊕ r1)` holds one
  pad and a public challenge, an odd number of pads, so the attacker cannot build it: the hash is a tag's,
  and the hash predicate says that a tag of some `Setup(k')` logged `Response(k', 'Tag')`. The reader's
  key is of a `Setup(k)` too, and the restriction `unique` (one `OnlyOnce`) makes `k = k'`.
-/
import Distribution.examples.jcs19_xor.OTYT06.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace OTYT06.Alive

open OTYT06

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- The usage of the reader's keys: pads of one group (D87). -/
def padU : Usage := { type := "pad", tag := "", data := some (pub "readerKeys") }

/-- `Setup(k)` was logged. -/
def setupAt (tr : ExecTrace) (k : Bytes) : Prop := ∃ j, ActionAt tr j (LAction.user (Action.Setup k))

/-- A tag of some `Setup(k)` logged `Response(k, 'Tag')`. -/
def tagged (tr : ExecTrace) : Prop :=
  ∃ j k, ActionAt tr j (LAction.user (Action.Response k (pub "Tag"))) ∧ setupAt tr k

/-- The tag already has every fresh XOR component when it releases the hash. -/
def taggedHash (c : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j k, ActionAt tr j (LAction.user (Action.Response k (pub "Tag"))) ∧ setupAt tr k ∧
    ∀ t, freshAt t ∈ xorArgs c → t < j

/-- A tag response whose hash contains the reader's fresh challenge. -/
def timedResponse (r : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j k, ActionAt tr j (LAction.user (Action.Response k (pub "Tag"))) ∧ setupAt tr k ∧
    ∀ t, r = freshAt t → t < j

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := True
  hashPred c tr := taggedHash c tr.erase
  padOf u := if u.type = "pad" then u.data else none
  padLabel _ := Label.secret

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by
    intro _ _ _ _ tr1 tr2 _ hle h
    obtain ⟨j, k, h1, ⟨j', h2⟩, born⟩ := h
    have e := Trace.erase.mono tr1 tr2 hle
    exact ⟨j, k, actionAt_later e h1, ⟨j', actionAt_later e h2⟩, born⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A reader key: a fresh pad with the secret label. -/
def rkey (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage padU tr ∧ isFresh k = true

theorem rkey_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : rkey k tr1) : rkey k tr2 :=
  let h3 := lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩
  ⟨h3.1, h3.2.1, h3.2.2, h.2.2.2⟩

theorem setupAt_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {k : Bytes} (h : setupAt tr1 k) : setupAt tr2 k :=
  let ⟨j, h⟩ := h; ⟨j, actionAt_later hle h⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Reader k kp => setupAt tr.erase k ∧ rkey kp tr
    | .Tag k x => setupAt tr.erase k ∧ x.Invariant tr
    | .Initiated r1 => r1.Publishable tr ∧ isFresh r1 = true
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Reader k kp => exact ⟨setupAt_later (Trace.erase.mono _ _ hle) h.1, rkey_later hle h.2⟩
    | Tag k x => exact ⟨setupAt_later (Trace.erase.mono _ _ hle) h.1, Bytes.Invariant.mono_fast x tr1 tr2 hle h.2⟩
    | Initiated r1 => exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, h.2⟩
    | _ => trivial

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Setup k => acts = [LAction.user (Action.Setup k), LAction.user (Action.KeyS k), LAction.user Action.OnlyOnce]
    | .AliveTag k _ r _ => setupAt tr.erase k ∧ LAction.user (Action.Ch r) ∈ acts ∧
        ∃ x m, LAction.user (Action.Eq x m) ∈ acts ∧ (x = m → timedResponse r tr.erase)
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hh (x : Bytes) : h(x) = node "h" [x] := app_free sig_known rfl (by decide)

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- What a publishable hash gives: its content is publishable, or a tag answered. -/
theorem hash_origin {tr : ProofTrace} {x : Bytes} (h : (node "h" [x]).Publishable tr) :
    x.Publishable tr ∨ taggedHash x tr.erase := by
  have hi := h.1
  rw [node_Invariant, shape_hash_eq] at hi
  exact hi.2 trivial

theorem hash_inv {tr : ProofTrace} {x : Bytes} (h : (node "h" [x]).Publishable tr) :
    x.Publishable tr ∨ tagged tr.erase :=
  (hash_origin h).imp_right fun ⟨j,k,reply,setup,_⟩ => ⟨j,k,reply,setup⟩

/-! ## Sums and pads -/

theorem xor2 (a b : Bytes) : xor(a, b) = mkXor [a, b] := app_xor sig_xor [a, b]

theorem atom (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) : b.view? AppF = none :=
  view_none_of_fresh hd h

theorem xor_Invariant {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (xor(a, b)).Invariant tr := by
  rw [xor2]
  exact mkXor_Invariant (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

/-- A reader key is a pad of the group `readerKeys`, and of no other. -/
theorem rkey_pad {k : Bytes} {tr : ProofTrace} (hk : rkey k tr) (grp : Bytes) :
    padIn tr (·.label tr) grp k ↔ grp = pub "readerKeys" := by
  have hu : k.usage tr = padU := by
    rcases hk.2.2.1 with hu | hc
    · exact hu
    · exfalso; rw [hk.2.1] at hc; exact secret_not_pub hc
  have hl : k.label tr = Label.secret := hk.2.1
  show AppPreds.padOf (k.usage tr) = some grp ∧ k.label tr = AppPreds.padLabel grp ↔ _
  rw [hu, hl]
  show (if padU.type = "pad" then padU.data else none) = some grp ∧ Label.secret = Label.secret ↔ _
  simp [padU, eq_comm]

/-- A publishable value is not a pad: pads have the secret label. -/
theorem not_pad_of_pub {x : Bytes} {tr : ProofTrace} (hx : x.Publishable tr) (grp : Bytes) :
    ¬ padIn tr (·.label tr) grp x := by
  intro hp
  have h2 : x.label tr = Label.secret := hp.2
  have hc := corrupt_of_canFlow hx.2
  rw [h2] at hc
  exact Label.not_isCorrupt_secret _ hc

/-- **The reader's answer `kp ⊕ k1`, a sum of two reader keys, is publishable**: it holds two pads of
    one group. -/
theorem keys_pub {tr : ProofTrace} {a b : Bytes} (ha : rkey a tr) (hb : rkey b tr) :
    (xor(a, b)).Publishable tr := by
  have hd := bytes_disjoint
  rw [xor2]
  have ea : xorArgs a = [a] := xorArgs_of_none (atom hd ha.2.2.2)
  have eb : xorArgs b = [b] := xorArgs_of_none (atom hd hb.2.2.2)
  have hfl : [a, b].flatMap xorArgs = [a, b] := by simp [ea, eb]
  refine mkXor_publishable_of ?_ ?_ ?_ <;> rw [hfl]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact ha.1
    · exact hb.1
  · intro x hx hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd ((rkey_pad ha _).2 rfl) (hn _)
    · exact absurd ((rkey_pad hb _).2 rfl) (hn _)
  · intro grp hg
    exfalso
    unfold padCount at hg
    by_cases hgr : grp = pub "readerKeys"
    · simp [(rkey_pad ha grp).2 hgr, (rkey_pad hb grp).2 hgr] at hg
    · simp [mt (rkey_pad ha grp).1 hgr, mt (rkey_pad hb grp).1 hgr] at hg

/-- **The core of `alive_tag`**: a publishable hash of `kp ⊕ r1` (a reader key and a public
    challenge) is a tag's. The sum holds one pad, so it is not publishable. -/
theorem timed_tagged_of_check {tr : ProofTrace} {kp r1 : Bytes} (hkp : rkey kp tr) (hr1 : r1.Publishable tr)
    (hr1f : isFresh r1 = true) (hm : (h(xor(kp, r1))).Publishable tr) : timedResponse r1 tr.erase := by
  have hd := bytes_disjoint
  rw [hh, xor2] at hm
  rcases hash_origin hm with hs | ht
  · exfalso
    have aa := atom hd hkp.2.2.2
    have ab := atom hd hr1f
    have hfl : [kp, r1].flatMap xorArgs = [kp, r1] := by simp [xorArgs_of_none aa, xorArgs_of_none ab]
    have hodd : padCount tr (·.label tr) (pub "readerKeys") (xorArgs (mkXor [kp, r1])) % 2 = 1 := by
      rw [padCount_mkXor (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro y (rfl | rfl)
        · exact .atom _ aa
        · exact .atom _ ab), hfl]
      unfold padCount
      simp [(rkey_pad hkp _).2 rfl, not_pad_of_pub hr1]
    exact not_pub_of_padCount hodd (Label.not_isCorrupt_secret _) hs
  · obtain ⟨j,k,reply,setup,born⟩ := ht
    refine ⟨j,k,reply,setup,?_⟩
    intro t eq
    apply born
    have ne : kp ≠ r1 := by
      rintro rfl
      exact not_pad_of_pub hr1 _ ((rkey_pad hkp _).2 rfl)
    rw [← eq, ← List.count_pos_iff, count_xor2_atoms (atom hd hkp.2.2.2) (atom hd hr1f)]
    simp [ne]

theorem tagged_of_check {tr : ProofTrace} {kp r1 : Bytes} (hkp : rkey kp tr) (hr1 : r1.Publishable tr)
    (hr1f : isFresh r1 = true) (hm : (h(xor(kp, r1))).Publishable tr) : tagged tr.erase := by
  obtain ⟨j,k,reply,setup,_⟩ := timed_tagged_of_check hkp hr1 hr1f hm
  exact ⟨j,k,reply,setup⟩

/-! ## The rules keep the invariant -/

theorem Setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.secret, padU)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [Setup]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rfl
    all_goals trivial
  · have h0 := lift3 hle (hfr 0 (by decide))
    have hk : rkey (Setup.k fr) tr' := ⟨h0.1, h0.2.1, h0.2.2, (hpos 0 (by decide)).1⟩
    have hsu : setupAt tr'.erase (Setup.k fr) := ⟨_, actionAt_of_loggedAt hlog (by simp [Setup])⟩
    intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hsu, hk⟩
    · exact ⟨hsu, hk.1⟩⟩

theorem reader1_ok : RuleInvF reader1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, reader1, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [reader1, List.mem_singleton] at hc
    subst hc
    have h0 := lift3 hle (hfr 0 (by decide))
    exact ⟨pub_label h0.1 h0.2.1, (hpos 0 (by decide)).1⟩
  · intro o ho
    simp only [reader1, List.mem_singleton] at ho
    subst ho
    have h0 := lift3 hle (hfr 0 (by decide))
    exact pub_label h0.1 h0.2.1⟩

theorem tag1_ok : RuleInvF tag1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  ⟨by
    intro σ hs fr tr hwf _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.In σ.r1)) (by simp [tag1])
    have h2 := hprems (Prem.linear (LFact.user (Fact.Tag σ.k σ.x))) (by simp [tag1])
    simp only [Prem.fact, stateInv_In] at h1
    simp only [Prem.fact, stateInv_user] at h2
    have h2 : setupAt tr.erase σ.k ∧ σ.x.Invariant tr := h2
    refine ⟨by simp [eventInv_mkInstance, tag1, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
    · intro c hc
      simp only [tag1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨setupAt_later (Trace.erase.mono _ _ hle) h2.1, Bytes.Invariant.mono_fast _ _ _ hle h2.2⟩
      · trivial
    · intro o ho
      simp only [tag1, List.mem_singleton] at ho
      subst ho
      have h1' := Bytes.Publishable.mono_fast _ _ _ hle h1
      have hx := Bytes.Invariant.mono_fast _ _ _ hle h2.2
      rw [hh]
      refine hash_publishable (xor_Invariant hx h1'.1) trivial
        ⟨tr.length, σ.k, actionAt_of_loggedAt hlog (by simp [tag1]), setupAt_later (Trace.erase.mono _ _ hle) h2.1, ?_⟩
      intro t ht
      exact freshAt_wellFormed (Bytes.wellFormed_of_invariant _ _ (xorArgs_Invariant'
        (xor_Invariant h2.2 h1.1) _ ht))⟩

theorem reader2_ok : RuleInvF reader2 (fun _ _ => (fun _ => Label.secret, padU)) := ⟨by
  intro σ hs fr tr hwf htr hfr hpos _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Initiated σ.r1))) (by simp [reader2])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Reader σ.k σ.kp))) (by simp [reader2])
  have h3 := hprems (Prem.linear (LFact.In σ.xoredhash)) (by simp [reader2])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  have h1 : σ.r1.Publishable tr ∧ isFresh σ.r1 = true := h1
  have h2 : setupAt tr.erase σ.k ∧ rkey σ.kp tr := h2
  have h0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reader2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · refine ⟨h2.1, by simp [reader2], σ.xoredhash, h(xor(σ.kp, σ.r1)), by simp [reader2], fun he => ?_⟩
      rw [he] at h3
      exact timed_tagged_of_check h2.2 h1.1 h1.2 h3
    all_goals trivial
  · intro c hc
    simp only [reader2, List.mem_singleton] at hc
    subst hc
    have h0' := lift3 hle h0
    exact ⟨setupAt_later (Trace.erase.mono _ _ hle) h2.1, ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩⟩
  · intro o ho
    simp only [reader2, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    exact keys_pub (rkey_later hle h2.2) ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩⟩

theorem tag2_ok : RuleInvF tag2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr hwf _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.In σ.newkey)) (by simp [tag2])
    have h2 := hprems (Prem.linear (LFact.user (Fact.Tag σ.k σ.x))) (by simp [tag2])
    simp only [Prem.fact, stateInv_In] at h1
    simp only [Prem.fact, stateInv_user] at h2
    have h2 : setupAt tr.erase σ.k ∧ σ.x.Invariant tr := h2
    refine ⟨by simp [eventInv_mkInstance, tag2, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [tag2]⟩⟩
    intro c hc
    simp only [tag2, List.mem_singleton] at hc
    subst hc
    exact ⟨setupAt_later (Trace.erase.mono _ _ hle) h2.1,
      xor_Invariant (Bytes.Invariant.mono_fast _ _ _ hle h2.2) (Bytes.Publishable.mono_fast _ _ _ hle h1).1⟩⟩

theorem desynchronized_ok : RuleInvF desynchronized (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ _
    exact ⟨by simp [eventInv_mkInstance, desynchronized, ActInv.inv],
      fun _ _ _ _ => ⟨by simp [desynchronized], by simp [desynchronized]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Setup_ok⟩
  · exact ⟨_, reader1_ok⟩
  · exact ⟨_, tag1_ok⟩
  · exact ⟨_, reader2_ok⟩
  · exact ⟨_, tag2_ok⟩
  · exact ⟨_, desynchronized_ok⟩

/-! ## The lemma -/

/-- Match the two setups using the model's uniqueness restriction. The response
precedes acceptance, and the challenge nonce was generated before the response. -/
theorem timed_tag_response {tr : ExecTrace} (h : tr.Reachable transition) (hres : Restrictions tr)
    {k1 kp r kpr : Bytes} {i : Nat} (hi : ActionAt tr i (.user (Action.AliveTag k1 kp r kpr))) :
    ActionAt tr i (.user (Action.Ch r)) ∧ ∃ j, ActionAt tr j (.user (Action.Response k1 (pub "Tag"))) ∧
      j < i ∧ ∀ t, r = freshAt t → t < j := by
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, ⟨j1, hj1⟩, ch, z, m, hmem, hall⟩ := act_inv hinv hi
  obtain ⟨j, k', hR, ⟨j2, hj2⟩, born⟩ := hall (hres.1 _ _ i ⟨ri, hri, hmem⟩)
  rw [Trace.erase_prefix] at hj1 hR hj2
  have hj1 := (actionAt_prefix hj1).2
  obtain ⟨before,hR⟩ := actionAt_prefix hR
  have hj2 := (actionAt_prefix hj2).2
  obtain ⟨r1, hr1, hm1, ha1⟩ := act_inv hinv hj1
  obtain ⟨r2, hr2, hm2, ha2⟩ := act_inv hinv hj2
  have ho1 : ActionAt trP.erase j1 (LAction.user Action.OnlyOnce) := ⟨r1, hr1, by rw [ha1]; simp⟩
  have ho2 : ActionAt trP.erase j2 (LAction.user Action.OnlyOnce) := ⟨r2, hr2, by rw [ha2]; simp⟩
  have he : j1 = j2 := hres.2.2.1 j1 j2 ⟨ho1, ho2⟩
  subst he
  have := eventLoggedAt_unique hr1 hr2
  subst this
  rw [ha1] at hm2
  simp only [List.mem_cons, List.not_mem_nil, or_false, LAction.user.injEq, Action.Setup.injEq,
    reduceCtorEq] at hm2
  subst hm2
  exact ⟨⟨ri,hri,ch⟩,j,hR,before,born⟩

theorem alive_tag_proof : alive_tag := by
  intro tr h _ hres k1 kp r kpr i hi
  obtain ⟨_,j,reply,_,_⟩ := timed_tag_response h hres hi
  exact ⟨j,reply⟩

end OTYT06.Alive

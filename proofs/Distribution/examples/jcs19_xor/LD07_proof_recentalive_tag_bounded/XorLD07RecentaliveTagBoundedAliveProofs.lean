/-
  Design document §16: the lemma `alive_tag` of `examples/jcs19-xor/LD07_proof-recentalive-tag-bounded.spthy` (Tamarin's printed copy of
  `LD07.spthy`, proven as `XorLD07AliveProofs.lean` with the sums' arguments in the printed order; the RFID protocol
  LD07: a tag holds `k0 ⊕ ki` and answers a challenge `r1` with `h(r1 ⊕ k0 ⊕ ki)`; the reader sends
  the next key as `ki ⊕ k(i+1)` and `h(k0 ⊕ k(i+1))`), proven with Bob DyLean's methodology,
  without hypotheses.

  The key `k0` of `Setup` is secret; every other fresh value is public, so `ki ⊕ k(i+1)` is
  publishable (the label of a sum is the meet of its elements'). `k0` is sent only inside hashes.
  The hash predicate says that `h(c)` is a tag's, with `Response(k, 'Tag')` logged and `k` an odd
  number of times in `c`, or a reader's `h(k ⊕ k1)`, with `Reader(k, kp)` logged and `k1` its
  fresh value. A tag's state holds its key an odd number of times: a publishable value holds a
  secret key an even number of times (`pub_of_count`), so the tag's updates keep the parity. When
  the reader accepts `h(k ⊕ kp ⊕ r1)` (the restriction `Eq`), the sum is not publishable (it holds
  `k` once), not a reader's (counting `kp`, `r1` and the reader's `k1`), so a tag's, with the key
  `k`: the only secret in the sum.
-/
import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.XorLD07RecentaliveTagBounded
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace LD07_proof_recentalive_tag_bounded.Alive

open LD07_proof_recentalive_tag_bounded

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- Each fresh XOR component of the input already exists when the tag hashes it. -/
def bornBefore (c : Bytes) (j : Nat) : Prop :=
  ∀ t, freshAt t ∈ xorArgs c → t < j

/-- `c` is hashed by a tag (`Response(k, 'Tag')` logged, `k` an odd number of times in `c`) or by a
    reader (`c = k ⊕ k1` for a step with `Reader(k, kp)` and its fresh value `k1`). -/
def hashed (c : Bytes) (tr : ExecTrace) : Prop :=
  (∃ j k, ActionAt tr j (LAction.user (Action.Response k (pub "Tag"))) ∧ (xorArgs c).count k % 2 = 1 ∧ bornBefore c j) ∨
  (∃ j k kp, ActionAt tr j (LAction.user (Action.Reader k kp)) ∧ c = xor(k, freshAt (j - 1)))

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := True
  hashPred x tr := hashed x tr.erase

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by
    intro _ _ _ _ tr1 tr2 _ hle h
    have e := Trace.erase.mono tr1 tr2 hle
    rcases h with ⟨j, k, h1, h2⟩ | ⟨j, k, kp, h1, h2⟩
    · exact .inl ⟨j, k, actionAt_later e h1, h2⟩
    · exact .inr ⟨j, k, kp, actionAt_later e h1, h2⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The key of `Setup`: a fresh value with the secret label. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage Usage.nothing tr ∧ isFresh k = true

theorem ltk_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ltk k tr1) : ltk k tr2 :=
  let h3 := lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩
  ⟨h3.1, h3.2.1, h3.2.2, h.2.2.2⟩

/-- A tag's state `x` for the key `k`: `k` occurs in `x` an odd number of times. -/
def tagState (k x : Bytes) (tr : ProofTrace) : Prop :=
  ltk k tr ∧ x.Invariant tr ∧ (xorArgs x).count k % 2 = 1

theorem tagState_later {k x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : tagState k x tr1) :
    tagState k x tr2 :=
  ⟨ltk_later hle h.1, Bytes.Invariant.mono_fast x tr1 tr2 hle h.2.1, h.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Reader k kp => ltk k tr ∧ kp.Publishable tr
    | .Tag k x => tagState k x tr
    | .Initiated r1 => r1.Publishable tr
    | .TagRunning _ _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Reader k kp => exact ⟨ltk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | Tag k x => exact tagState_later hle h
    | Initiated r1 => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | TagRunning _ _ => trivial

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Response k _ => ltk k tr
    | .Reader k _ => ltk k tr ∧ (freshAt (tr.length - 1)).Publishable tr
    | .AliveTag k _ r _ => ∃ x m kp, LAction.user (Action.Eq x m) ∈ acts ∧
        LAction.user (Action.KeyS kp) ∈ acts ∧ LAction.user (Action.Ch r) ∈ acts ∧
        (x = m → ∃ j, ActionAt tr.erase j (LAction.user (Action.Response k (pub "Tag"))) ∧
          (kp ≠ r → ∀ t, r = freshAt t → t < j))
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hh (x : Bytes) : h(x) = node "h" [x] := app_free sig_known rfl (by decide)

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- What a publishable hash gives. -/
theorem hash_inv {tr : ProofTrace} {x : Bytes} (h : (node "h" [x]).Publishable tr) :
    x.Publishable tr ∨ hashed x tr.erase := by
  have hi := h.1
  rw [node_Invariant, shape_hash_eq] at hi
  exact hi.2 trivial

/-- A secret key is not publishable. -/
theorem ltk_not_pub {k : Bytes} {tr : ProofTrace} (hk : ltk k tr) (hp : k.Publishable tr) : False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hk.2.1] at hc
  exact Label.not_isCorrupt_secret _ hc

theorem ne_of_pub {a k : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hk : ltk k tr) : a ≠ k :=
  fun h => ltk_not_pub hk (h ▸ ha)

/-! ## Sums -/

theorem xor2 (a b : Bytes) : xor(a, b) = mkXor [a, b] := app_xor sig_xor [a, b]

theorem hZ : ∀ n, sig.hasSym "zero" n = true → n = 0 := by
  intro n h
  have hall : (sig.funs.all fun s => s.name != "zero" || s.arity == 0) = true := by decide
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  have := List.all_eq_true.1 hall s hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h1 | h1
  · exact absurd hsn.1 h1
  · omega

theorem good (hd : BytesDisjoint) {b : Bytes} (h : IsNormal sig b) : XGood b :=
  isNormal_xgood hd sig_multiset sig_dh sig_xor hZ (by decide) h

theorem atom (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) : b.view? AppF = none :=
  view_none_of_fresh hd h

theorem xor_Invariant {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (xor(a, b)).Invariant tr := by
  rw [xor2]
  exact mkXor_Invariant (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem xor_pub {tr : ProofTrace} {a b : Bytes} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (xor(a, b)).Publishable tr := by
  rw [xor2]
  exact mkXor_publishable (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

/-- A publishable value holds a secret key an even number of times. -/
theorem even_of_pub {tr : ProofTrace} {v k : Bytes} (hv : v.Publishable tr) (hk : ltk k tr) :
    (xorArgs v).count k % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one ((xorArgs v).count k) with h | h
  · exact h
  · exact absurd (pub_of_count hv h) (fun hp => ltk_not_pub hk hp)

/-- The elements of `(a ⊕ b) ⊕ c`, for atoms. -/
theorem count3 {a b c : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none)
    (hc : c.view? AppF = none) (x : Bytes) :
    (xorArgs (mkXor [mkXor [a, b], c])).count x =
      ((if a = x then 1 else 0) + (if b = x then 1 else 0) + (if c = x then 1 else 0)) % 2 := by
  have g := mkXor_good (l := [a, b]) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl)
    · exact .atom _ ha
    · exact .atom _ hb)
  rw [count_xor2 g (.atom c hc), count_xor2_atoms ha hb, count_atom hc]
  omega

/-- **The core of `alive_tag`**: a publishable hash of `k ⊕ kp ⊕ r1` (the secret key `k`, a public key
    `kp` and a public challenge `r1`) was a tag's, with the key `k`. -/
theorem timed_response_of_hash {tr : ProofTrace} (htr : tr.Invariant) {k kp r1 : Bytes} (hk : ltk k tr)
    (hkp : kp.Publishable tr) (hkpf : isFresh kp = true) (hr1 : r1.Publishable tr)
    (hr1f : isFresh r1 = true) (hm : (h(xor(xor(k, kp), r1))).Publishable tr) :
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Response k (pub "Tag"))) ∧
      (kp ≠ r1 → ∀ t, r1 = freshAt t → t < j) := by
  have hd := bytes_disjoint
  have ak := atom hd hk.2.2.2
  have akp := atom hd hkpf
  have ar1 := atom hd hr1f
  have n1 := ne_of_pub hkp hk
  have n2 := ne_of_pub hr1 hk
  rw [hh, xor2, xor2] at hm
  rcases hash_inv hm with hs | ⟨j, k', hR, hodd, born⟩ | ⟨j, k', kp', hR, he⟩
  · -- the sum is publishable: so is `k`, which it holds once
    have := even_of_pub hs hk
    rw [count3 ak akp ar1] at this
    simp [n1, n2] at this
  · -- a tag's: its key is the only secret in the sum
    have hjl : j < tr.length := by
      obtain ⟨ri, hri, -⟩ := hR
      have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
      rw [Trace.length_erase] at this; omega
    obtain ⟨ri, -, -, hk'⟩ := act_inv htr hR
    have hk'' := ltk_later (Trace.prefix_le tr j) hk'
    rw [count3 ak akp ar1] at hodd
    by_cases hkk : k = k'
    · refine ⟨j, hkk ▸ hR, ?_⟩
      intro diff t ht
      apply born
      rw [← ht, ← List.count_pos_iff]
      rw [count3 ak akp ar1]
      simp [Ne.symm n2, diff]
    · simp [hkk, ne_of_pub hkp hk'', ne_of_pub hr1 hk''] at hodd
  · -- a reader's `k' ⊕ k1`: impossible, counting `kp`, `r1` and `k1`
    exfalso
    have hjl : j < tr.length := by
      obtain ⟨ri, hri, -⟩ := hR
      have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
      rw [Trace.length_erase] at this; omega
    have hpj : (tr.prefix j).length = j := by rw [Trace.length_prefix]; omega
    obtain ⟨-, -, -, ⟨hk', hf⟩⟩ := act_inv htr hR
    rw [hpj] at hf
    have hle : tr.prefix j ≤ tr := Trace.prefix_le tr j
    have hk'' := ltk_later hle hk'
    have hf' := Bytes.Publishable.mono_fast _ _ _ hle hf
    have af := atom hd (isFresh_freshAt (j - 1))
    have ak' := atom hd hk''.2.2.2
    rw [xor2] at he
    have hc := fun x => congrArg (fun v => (xorArgs v).count x) he
    have e1 := hc kp
    have e2 := hc r1
    have e3 := hc (freshAt (j - 1))
    simp only [count3 ak akp ar1, count_xor2_atoms ak' af] at e1 e2 e3
    have m1 := ne_of_pub hkp hk''
    have m2 := ne_of_pub hr1 hk''
    have m3 := ne_of_pub hf' hk''
    have m4 := ne_of_pub hf' hk
    by_cases h1 : kp = r1
    · subst h1
      by_cases h2 : freshAt (j - 1) = kp
      · simp [h2, Ne.symm n1, Ne.symm m1] at e1
      · simp [Ne.symm h2, Ne.symm m3, Ne.symm m4] at e3
    · by_cases h2 : freshAt (j - 1) = kp
      · by_cases h3 : freshAt (j - 1) = r1
        · exact h1 (h2.symm.trans h3)
        · simp [h3, h1, Ne.symm n2, Ne.symm m2] at e2
      · simp [h2, Ne.symm h1, Ne.symm n1, Ne.symm m1] at e1

/-- The untimed consequence used for tag aliveness. -/
theorem response_of_hash {tr : ProofTrace} (htr : tr.Invariant) {k kp r1 : Bytes} (hk : ltk k tr)
    (hkp : kp.Publishable tr) (hkpf : isFresh kp = true) (hr1 : r1.Publishable tr)
    (hr1f : isFresh r1 = true) (hm : (h(xor(xor(k, kp), r1))).Publishable tr) :
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Response k (pub "Tag"))) := by
  obtain ⟨j,h,_⟩ := timed_response_of_hash htr hk hkp hkpf hr1 hr1f hm
  exact ⟨j,h⟩

/-! ## The rules keep the invariant -/

theorem Setup_ok : RuleInvF Setup
    (fun _ i => (fun _ => if i = 0 then Label.secret else Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Setup]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  simp only [ite_true, Nat.one_ne_zero, ite_false] at h0 h1
  have hk : ltk (fr[0]) tr' := ⟨h0.1, h0.2.1, h0.2.2, (hpos 0 (by decide)).1⟩
  have hk1 : (fr[1]).Publishable tr' := pub_label h1.1 h1.2.1
  have hd := bytes_disjoint
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨hk, hk1⟩
  · refine ⟨hk, xor_Invariant hk.1 hk1.1, ?_⟩
    have hne : Setup.k1 fr ≠ Setup.k0 fr := ne_of_pub hk1 hk
    rw [xor2, count_xor2_atoms (a := Setup.k0 fr) (b := Setup.k1 fr) (atom hd hk.2.2.2)
      (atom hd (hpos 1 (by decide)).1)]
    simp [hne]⟩

theorem reader1_ok : RuleInvF reader1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    refine ⟨by simp [eventInv_mkInstance, reader1, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · intro c hc
      simp only [reader1, List.mem_singleton] at hc
      subst hc
      have h0 := lift3 hle (hfr 0 (by decide))
      exact pub_label h0.1 h0.2.1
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
    have h2 : tagState σ.k σ.x tr := h2
    have hd := bytes_disjoint
    refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [tag1, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | trivial | exact h2.1
    · intro c hc
      simp only [tag1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact tagState_later hle h2
      · trivial
    · intro o ho
      simp only [tag1, List.mem_singleton] at ho
      subst ho
      have h2' := tagState_later hle h2
      have h1' := Bytes.Publishable.mono_fast _ _ _ hle h1
      rw [hh]
      refine hash_publishable (xor_Invariant h1'.1 h2'.2.1) trivial (.inl ⟨tr.length, σ.k,
        actionAt_of_loggedAt hlog (by simp [tag1]), ?_, ?_⟩)
      · rw [xor2, count_xor2 (good hd hwf.1) (good hd hwf.2.2)]
        have := even_of_pub h1' h2'.1
        have := h2.2.2
        omega
      · intro t ht
        exact freshAt_wellFormed (Bytes.wellFormed_of_invariant _ _ (xorArgs_Invariant'
          (xor_Invariant h1.1 h2.2.1) _ ht))⟩

theorem reader2_ok : RuleInvF reader2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf htr hfr hpos _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Initiated σ.r1))) (by simp [reader2])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Reader σ.k σ.kp))) (by simp [reader2])
  have h3 := hprems (Prem.linear (LFact.In σ.xoredhash)) (by simp [reader2])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  have h1 : σ.r1.Publishable tr := h1
  have h2 : ltk σ.k tr ∧ σ.kp.Publishable tr := h2
  have h0 := hfr 0 (by decide)
  have hk1 : reader2.k1 fr = freshAt (tr.length - 1) := by
    have := (hpos 0 (by decide)).2
    simp only [reader2] at this
    exact this
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reader2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h2.1, by rw [← hk1]; exact pub_label h0.1 h0.2.1⟩
    · refine ⟨σ.xoredhash, h(xor(xor(σ.k, σ.kp), σ.r1)), σ.kp, by simp [reader2], by simp [reader2], by simp [reader2], fun he => ?_⟩
      rw [he] at h3
      exact timed_response_of_hash htr h2.1 h2.2 hwf.2.2.1 h1 hwf.1 h3
    all_goals first | trivial | exact h2.1
  · intro c hc
    simp only [reader2, List.mem_singleton] at hc
    subst hc
    have h0' := lift3 hle h0
    exact ⟨ltk_later hle h2.1, pub_label h0'.1 h0'.2.1⟩
  · intro o ho
    simp only [reader2, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    have hk := ltk_later hle h2.1
    have hkp := Bytes.Publishable.mono_fast _ _ _ hle h2.2
    have hf := pub_label h0'.1 h0'.2.1
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨xor_pub hf hkp, ?_⟩
    rw [hh]
    exact hash_publishable (xor_Invariant hk.1 hf.1) trivial
      (.inr ⟨tr.length, σ.k, σ.kp, actionAt_of_loggedAt hlog (by simp [reader2]), by rw [← hk1]⟩)⟩

theorem tag2_ok : RuleInvF tag2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr hwf _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.In ⟪σ.newkey, σ.newhash⟫)) (by simp [tag2])
    have h2 := hprems (Prem.linear (LFact.user (Fact.Tag σ.k σ.x))) (by simp [tag2])
    simp only [Prem.fact, stateInv_In] at h1
    simp only [Prem.fact, stateInv_user] at h2
    have h2 : tagState σ.k σ.x tr := h2
    have hn := tuple_args_publishable sig_known rfl h1 (by simp) σ.newkey (by simp)
    have hd := bytes_disjoint
    refine ⟨by simp [eventInv_mkInstance, tag2, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [tag2]⟩⟩
    intro c hc
    simp only [tag2, List.mem_singleton] at hc
    subst hc
    have h2' := tagState_later hle h2
    have hn' := Bytes.Publishable.mono_fast _ _ _ hle hn
    refine ⟨h2'.1, xor_Invariant hn'.1 h2'.2.1, ?_⟩
    rw [xor2, count_xor2 (good hd hwf.1) (good hd hwf.2.2.2)]
    have := even_of_pub hn' h2'.1
    have := h2.2.2
    omega⟩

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

/-- **`alive_tag`**, proven with Bob DyLean's methodology: the reader's check
    `Eq(xoredhash, h(k ⊕ kp ⊕ r1))` holds (a restriction), and an accepted hash was a tag's, with
    the key `k`. -/
theorem alive_tag_proof : alive_tag := by
  intro tr h _ hres k1 kp r kpr i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, z, m, _, hmem, _, _, hall⟩ := act_inv hinv hi
  obtain ⟨j, hj, _⟩ := hall (hres.1 _ _ i ⟨ri, hri, hmem⟩)
  rw [Trace.erase_prefix] at hj
  exact ⟨j, (actionAt_prefix hj).2⟩

end LD07_proof_recentalive_tag_bounded.Alive

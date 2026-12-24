/-
  Design document §14 item 38 (D204–D206): `alive` of `examples/csf26-ac/fast/CRxor.spthy` (the copy that declares `xorr/2 [AC,NDC]`), the copy
  whose exclusive or is the user-defined AC symbol `xorr` with unit `zeroo`, with Bob DyLean's labels: the
  proof of `Distribution/examples/csf18_xor/CRxor/Proofs.lean` ported (`XorNormal.lean`'s counting lemmas for `xorr`,
  `TamarinDyLean/ProtocolProofs/ACXorNormal.lean`; `KnownEqsAC` and the `_ac` proof setup; a sum of `xorr` is a generic node).
  The printed rules order the elements of the sums differently (`xorr(~k, ~nb, na)`), which the predicate
  `responded` and the counting follow. The original's description follows.
-/
/-
  Design document §16: the lemma `alive` of `examples/features/xor/CRxor.spthy`, a challenge-response
  protocol whose response is `h(na ⊕ k ⊕ nb)`, proven with Bob DyLean's methodology, without
  hypotheses.

  The keys of `Setup` are secret. The hash predicate says that `h(x)` hashes `na' ⊕ k' ⊕ nb'` for the
  `na'` and `k'` of a responder step (`Neq(na', zero)`, `Response(k')`) and the fresh `nb'` of that
  step; it cannot speak of labels, so the action invariants carry them: `k'` is a key, `na'` and
  `nb'` are publishable. When the initiator accepts `h(na ⊕ k ⊕ nb)`, either the sum is publishable,
  and then so is `k = (na ⊕ k ⊕ nb) ⊕ na ⊕ nb`, or it is a responder's, and then
  `k ⊕ k' = na ⊕ nb ⊕ na' ⊕ nb'` is publishable, which makes `k` publishable unless `k = k'`
  (counting elements modulo 2, `TamarinDyLean/ProtocolProofs/XorNormal.lean`). A secret key is not publishable.
-/
import Distribution.examples.csf26_ac.fast.CRxor.Theory
import TamarinDyLean.ProtocolProofs.ACXorNormal
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace CRXOR

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- `x` is `na ⊕ k ⊕ nb` for a responder step at `j`: `Response(k)`, `Neq(na, zero)`, and its fresh
    value `nb`, generated at `j - 1`. -/
def responded (x : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j na k, ActionAt tr j (LAction.user (Action.Response k)) ∧
    ActionAt tr j (LAction.user (Action.Neq na zeroo())) ∧ x = xorr(xorr(k, freshAt (j - 1)), na)

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := True
  hashPred x tr := responded x tr.erase

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by
    intro _ _ _ _ tr1 tr2 _ hle h
    obtain ⟨j, na, k, h1, h2, h3⟩ := h
    exact ⟨j, na, k, actionAt_later (Trace.erase.mono tr1 tr2 hle) h1,
      actionAt_later (Trace.erase.mono tr1 tr2 hle) h2, h3⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A key of `Setup`: a fresh value with the secret label. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage Usage.nothing tr ∧ isFresh k = true

theorem ltk_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ltk k tr1) : ltk k tr2 :=
  let h3 := lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩
  ⟨h3.1, h3.2.1, h3.2.2, h.2.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .InitLTK k => ltk k tr
    | .RespLTK k => ltk k tr
    | .Initiated na => na.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | InitLTK k => exact ltk_later hle h
    | RespLTK k => exact ltk_later hle h
    | Initiated na => exact Bytes.Publishable.mono_fast _ _ _ hle h

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Response k => ltk k tr ∧ (freshAt (tr.length - 1)).Publishable tr
    | .Neq na _ => na.Publishable tr ∧ XGoodU na
    | .Alive _ k => ∃ x m, LAction.user (Action.Eq x m) ∈ acts ∧
        (x = m → ∃ j, ActionAt tr.erase j (LAction.user (Action.Response k)))
    | _ => True

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

theorem hh (x : Bytes) : h(x) = node "h" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- What a publishable hash gives. -/
theorem hash_inv {tr : ProofTrace} {x : Bytes} (h : (node "h" [x]).Publishable tr) :
    x.Publishable tr ∨ responded x tr.erase := by
  have hi := h.1
  rw [node_Invariant, shape_hash_eq] at hi
  exact hi.2 trivial

/-- A secret key is not publishable. -/
theorem ltk_not_pub {k : Bytes} {tr : ProofTrace} (hk : ltk k tr) (hp : k.Publishable tr) : False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hk.2.1] at hc
  exact Label.not_isCorrupt_secret _ hc

/-! ## Sums -/

theorem xor2 (a b : Bytes) : xorr(a, b) = mkXorU [a, b] := app_xorU sig_multiset sig_dh sig_xor sig_ac (by decide) [a, b]

theorem hZ : ∀ n, sig.hasSym "zeroo" n = true → n = 0 := by
  intro n h
  have hall : (sig.funs.all fun s => s.name != "zeroo" || s.arity == 0) = true := by decide
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  have := List.all_eq_true.1 hall s hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h1 | h1
  · exact absurd hsn.1 h1
  · omega

theorem good (hd : BytesDisjoint) {b : Bytes} (h : IsNormal sig b) : XGoodU b :=
  isNormal_xgoodU hd sig_multiset sig_dh sig_xor sig_ac (by decide) hZ (by decide) h

theorem good_fresh (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) : XGoodU b :=
  .atom b (view_none_of_fresh hd h)

/-- The number of times `x` occurs in the elements of a fresh value. -/
theorem count_fresh (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) (x : Bytes) :
    (xorArgsU b).count x = if b = x then 1 else 0 := by
  rw [xorArgs_of_noneU (view_none_of_fresh hd h)]
  simp [List.count_cons]

theorem xor_Invariant {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (xorr(a, b)).Invariant tr := by
  rw [xor2]
  rw [← mkAC_xorr]
  obtain ⟨hunit, hres, hrole, hpriv, -⟩ := sig_knownAC.of_mem (show xorrSym ∈ sig.ac by simp [sig_ac, xorrSym])
  exact mkAC_Invariant hres hrole hpriv hunit (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem mkXor_pub {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (mkXorU args).Publishable tr := by
  rw [← mkAC_xorr]
  obtain ⟨hunit, hres, hrole, hpriv, -⟩ := sig_knownAC.of_mem (show xorrSym ∈ sig.ac by simp [sig_ac, xorrSym])
  exact mkAC_publishable hres hrole hpriv hunit h

/-- An element that occurs an odd number of times in a publishable `xorr`-sum is publishable
    (`pub_of_count` for `xorr`: `acArgs_publishable`). -/
theorem pub_of_countU {tr : ProofTrace} {v x : Bytes} (hv : v.Publishable tr)
    (h : (xorArgsU v).count x % 2 = 1) : x.Publishable tr := by
  obtain ⟨-, hres, hrole, hpriv, -⟩ := sig_knownAC.of_mem (show xorrSym ∈ sig.ac by simp [sig_ac, xorrSym])
  have := acArgs_publishable (s := xorrSym) hres hrole hpriv hv x
  rw [acArgs_xorr] at this
  exact this (List.count_pos_iff.1 (by omega))

/-! ## The rules keep the invariant -/

theorem Setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Setup]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hk : ltk (fr[0]) tr' := ⟨h0.1, h0.2.1, h0.2.2, (hpos 0 (by decide)).1⟩
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hk
  · exact hk⟩

theorem initiator_ok : RuleInvF initiator (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    refine ⟨by simp [eventInv_mkInstance, initiator, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · intro c hc
      simp only [initiator, List.mem_singleton] at hc
      subst hc
      have h0 := lift3 hle (hfr 0 (by decide))
      exact pub_label h0.1 h0.2.1
    · intro o ho
      simp only [initiator, List.mem_singleton] at ho
      subst ho
      have h0 := lift3 hle (hfr 0 (by decide))
      exact pub_label h0.1 h0.2.1⟩

theorem responder_ok : RuleInvF responder (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  have h1 := hprems (Prem.linear (LFact.In σ.na)) (by simp [responder])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.RespLTK σ.k))) (by simp [responder])
  simp only [Prem.fact, stateInv_In] at h1
  simp only [Prem.fact, stateInv_user] at h2
  have h2 : ltk σ.k tr := h2
  have h0 := hfr 0 (by decide)
  have hnb : responder.nb fr = freshAt (tr.length - 1) := by
    have := (hpos 0 (by decide)).2
    simp only [responder] at this
    exact this
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [responder], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [responder, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨h2, ?_⟩
      rw [← hnb]
      exact pub_label h0.1 h0.2.1
    · exact ⟨h1, good bytes_disjoint hwf.1⟩
    · trivial
  · intro o ho
    simp only [responder, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    have hna := Bytes.Publishable.mono_fast _ _ _ hle h1
    have hk := ltk_later hle h2
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, pub_label h0'.1 h0'.2.1⟩
    rw [hh]
    refine hash_publishable (xor_Invariant (xor_Invariant hk.1 h0'.1) hna.1) trivial ?_
    exact ⟨tr.length, σ.na, σ.k, actionAt_of_loggedAt hlog (by simp [responder]),
      actionAt_of_loggedAt hlog (by simp [responder]), by rw [← hnb]⟩⟩

/-- **The core of `alive`**: a publishable hash of `na ⊕ k ⊕ nb` (a public `na` and `nb`, a key `k`)
    comes from a responder step with `Response(k)`. -/
theorem response_of_hash {tr : ProofTrace} (htr : tr.Invariant) {na k nb : Bytes}
    (hna : na.Publishable tr) (hnaf : isFresh na = true) (hk : ltk k tr) (hnb : nb.Publishable tr)
    (hnbn : IsNormal sig nb) (hm : (h(xorr(xorr(k, na), nb))).Publishable tr) :
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Response k)) := by
  have hd := bytes_disjoint
  have gna := good_fresh hd hnaf
  have gk := good_fresh hd hk.2.2.2
  have gnb := good hd hnbn
  have gnak := mkXor_goodU (l := [k, na]) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)
  rw [hh, xor2, xor2] at hm
  rcases hash_inv hm with hs | ⟨j, na', k', hR, hN, he⟩
  · -- the sum is publishable: so is `k`
    exfalso
    have hsum := mkXor_pub (args := [mkXorU [mkXorU [k, na], nb], na, nb]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl) <;> assumption)
    have gs := mkXor_goodU (l := [mkXorU [k, na], nb]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)
    apply ltk_not_pub hk
    refine pub_of_countU hsum ?_
    rw [count_xorArgs_mkXorU (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl) <;> assumption)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
    rw [count_xor2U gnak gnb, count_xor2U gk gna, count_fresh hd hnaf, count_fresh hd hk.2.2.2]
    by_cases h1 : na = k <;> simp [h1] <;> omega
  · -- a responder's sum: its key is `k`
    have hjl : j < tr.length := by
      obtain ⟨ri, hri, -⟩ := hR
      have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
      rw [Trace.length_erase] at this; omega
    have hpj : (tr.prefix j).length = j := by rw [Trace.length_prefix]; omega
    obtain ⟨-, -, -, ⟨hk', hnb'⟩⟩ := act_inv htr hR
    obtain ⟨-, -, -, ⟨hna', gna'⟩⟩ := act_inv htr hN
    rw [hpj] at hnb'
    have hle : tr.prefix j ≤ tr := Trace.prefix_le tr j
    have hk'' := ltk_later hle hk'
    have hnb'' := Bytes.Publishable.mono_fast _ _ _ hle hnb'
    have hna'' := Bytes.Publishable.mono_fast _ _ _ hle hna'
    by_cases hkk : k = k'
    · exact ⟨j, hkk ▸ hR⟩
    exfalso
    have gk' := good_fresh hd hk''.2.2.2
    have gnb' := good_fresh hd (isFresh_freshAt (j - 1))
    have gnak' := mkXor_goodU (l := [k', freshAt (j - 1)]) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)
    rw [xor2, xor2] at he
    have hcnt := fun x => congrArg (fun v => (xorArgsU v).count x) he
    have hsum := mkXor_pub (args := [na, nb, na', freshAt (j - 1)]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl | rfl) <;> assumption)
    apply ltk_not_pub hk
    refine pub_of_countU hsum ?_
    rw [count_xorArgs_mkXorU (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl | rfl) <;> assumption)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
    have hx := hcnt k
    rw [count_xor2U gnak gnb, count_xor2U gk gna, count_xor2U gnak' gna', count_xor2U gk' gnb',
      count_fresh hd hnaf, count_fresh hd hk.2.2.2, count_fresh hd hk''.2.2.2,
      count_fresh hd (isFresh_freshAt (j - 1))] at hx
    rw [count_fresh hd hnaf, count_fresh hd (isFresh_freshAt (j - 1))]
    have hk'k : ¬ k' = k := fun h => hkk h.symm
    simp only [hk'k, ↓reduceIte] at hx
    by_cases h1 : na = k <;> by_cases h2 : freshAt (j - 1) = k <;> simp only [h1, h2, ↓reduceIte] at hx ⊢ <;> omega

theorem initiator2_ok : RuleInvF initiator2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr hwf htr _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Initiated σ.na))) (by simp [initiator2])
    have h2 := hprems (Prem.persistent (LFact.user (Fact.InitLTK σ.k))) (by simp [initiator2])
    have h3 := hprems (Prem.linear (LFact.In ⟪σ.m, σ.nb⟫)) (by simp [initiator2])
    simp only [Prem.fact, stateInv_user] at h1 h2
    simp only [Prem.fact, stateInv_In] at h3
    have h1 : σ.na.Publishable tr := h1
    have h2 : ltk σ.k tr := h2
    have hm := tuple_args_publishableAC sig_knownAC rfl h3 (by simp) σ.m (by simp)
    have hnb := tuple_args_publishableAC sig_knownAC rfl h3 (by simp) σ.nb (by simp)
    refine ⟨?_, fun _ _ _ _ => ⟨by simp [initiator2], by simp [initiator2]⟩⟩
    rw [eventInv_mkInstance]
    intro a ha
    simp only [initiator2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨h(xorr(xorr(σ.k, σ.na), σ.nb)), σ.m, by simp [initiator2], fun he => ?_⟩
      rw [← he] at hm
      exact response_of_hash htr h1 hwf.1 h2 hnb hwf.2.2.2 hm
    · trivial⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · exact ⟨_, Setup_ok⟩
  · exact ⟨_, initiator_ok⟩
  · exact ⟨_, responder_ok⟩
  · exact ⟨_, initiator2_ok⟩

/-! ## The lemma -/

/-- **`alive`**, proven with Bob DyLean's methodology: the initiator's check `Eq(h(na ⊕ k ⊕ nb), m)`
    holds (a restriction), and an accepted hash comes from a responder with the key `k`. -/
theorem alive_proof : alive := by
  intro tr h _ hres x y i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, z, m, hmem, hall⟩ := act_inv hinv hi
  obtain ⟨j, hj⟩ := hall (hres.1 _ _ i ⟨ri, hri, hmem⟩)
  rw [Trace.erase_prefix] at hj
  exact ⟨j, (actionAt_prefix hj).2⟩

end CRXOR

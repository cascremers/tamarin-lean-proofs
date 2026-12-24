/-
  Design document §14 item 31 (D99): `alive` of `examples/sapic/fast/feature-xor/CRxor.spthy`, on
  Tamarin's translation of the process `new ~k; !(Initiator || Responder)` (a challenge-response
  protocol whose response is `h(na ⊕ k ⊕ nb)`), with Bob DyLean's methodology and the origin lemmas;
  built separately, as its theory is also named `CRXOR` (as `examples/features/xor/CRxor.spthy`,
  whose proof `XorCRxorProofs` this one follows).

  The key `~k` is secret. The hash predicate says that `h(x)` hashes `k' ⊕ nb' ⊕ na'` for the state
  `State_112111211(k', nb', na')` that the responder stores with `Response(k')` before its output
  (a stored fact, whose invariant carries the labels: `k'` is the key, `nb'` and `na'` are
  publishable). The initiator's check `if h(k ⊕ na ⊕ nb) = m` is the restriction `predicate_eq` on
  `Pred_Eq(h(k ⊕ na ⊕ nb), m)`; its state `State_111111111(k, na, m, nb)` records that if the check
  holds, `Response(k)` was logged: either the sum is publishable, and then so is `k`, or it is a
  responder's, and then `k ⊕ k'` is publishable, which makes `k` publishable unless `k = k'`
  (counting elements modulo 2, `TamarinDyLean/ProtocolProofs/XorNormal.lean`). At the lemma level, `Alive(na, k)`
  is logged after that check (the origin lemmas), so the check holds.
-/
import Distribution.examples.sapic.fast.feature_xor.CRxor.Theory
import Distribution.Shared.SAPIC.FeatureTests
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin Tamarin.SapicF
open Tamarin.Notation

namespace CRXOR

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- `x` is the responder's sum `k ⊕ nb ⊕ na` of a stored state `State_112111211(k, nb, na)`. -/
def responded (x : Bytes) (tr : ExecTrace) : Prop :=
  ∃ k na nb, x = xor(xor(k, nb), na) ∧ Stored tr (Fact.State_112111211 k nb na)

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
    obtain ⟨k, na, nb, he, hs⟩ := h
    exact ⟨k, na, nb, he, hs.later (Trace.erase.mono tr1 tr2 hle)⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The key: a value with the secret label. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop := k.Invariant tr ∧ k.label tr = Label.secret

theorem ltk_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ltk k tr1) : ltk k tr2 :=
  ⟨Bytes.Invariant.mono_fast k tr1 tr2 hle h.1,
    by rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant k tr1 h.1)]; exact h.2⟩

theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 := Bytes.Publishable.mono_fast x tr1 tr2 hle h

/-- `Response(k)` was logged. -/
def responseOf (k : Bytes) (tr : ExecTrace) : Prop := ∃ j, ActionAt tr j (LAction.user (Action.Response k))

theorem responseOf_later {k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : responseOf k tr1) :
    responseOf k tr2 := let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_1 k | .Semistate_11 k | .State_11 k | .State_111 k | .State_112 k | .State_1111 k
    | .State_1121 k => ltk k tr
    | .State_11111 k na | .State_111111 k na | .State_1111111 k na | .State_11211 k na =>
        ltk k tr ∧ na.Publishable tr
    | .State_11111111 k na m nb => ltk k tr ∧ na.Publishable tr ∧ m.Publishable tr ∧ nb.Publishable tr
    | .State_111111111 k na m nb => h(xor(xor(k, na), nb)) = m → responseOf k tr.erase
    | .State_112111 k nb na | .State_1121112 k nb na | .State_11211121 k nb na =>
        ltk k tr ∧ nb.Publishable tr ∧ na.Publishable tr
    | .State_112111211 k nb na => ltk k tr ∧ nb.Publishable tr ∧ na.Publishable tr ∧
        isFresh k = true ∧ isFresh nb = true ∧ XGood na ∧ responseOf k tr.erase
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono _ _ hle
    cases f with
    | State_1 | Semistate_11 | State_11 | State_111 | State_112 | State_1111 | State_1121 =>
      exact ltk_later hle h
    | State_11111 | State_111111 | State_1111111 | State_11211 => exact ⟨ltk_later hle h.1, pub_later hle h.2⟩
    | State_11111111 => exact ⟨ltk_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2.1, pub_later hle h.2.2.2⟩
    | State_111111111 => exact fun e => responseOf_later he (h e)
    | State_112111 | State_1121112 | State_11211121 =>
      exact ⟨ltk_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2⟩
    | State_112111211 =>
      exact ⟨ltk_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1, responseOf_later he h.2.2.2.2.2.2⟩
    | _ => trivial

instance actInv : ActInv Action where
  inv _ _ _ := True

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
    x.Publishable tr ∨ responded x tr.erase := by
  have hi := h.1
  rw [node_Invariant, shape_hash_eq] at hi
  exact hi.2 trivial

/-- A secret key is not publishable. -/
theorem ltk_not_pub {k : Bytes} {tr : ProofTrace} (hk : ltk k tr) (hp : k.Publishable tr) : False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hk.2] at hc
  exact Label.not_isCorrupt_secret _ hc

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

theorem good_fresh (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) : XGood b :=
  .atom b (view_none_of_fresh hd h)

/-- The number of times `x` occurs in the elements of a fresh value. -/
theorem count_fresh (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) (x : Bytes) :
    (xorArgs b).count x = if b = x then 1 else 0 := by
  rw [xorArgs_of_none (view_none_of_fresh hd h)]
  simp [List.count_cons]

theorem xor_Invariant {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (xor(a, b)).Invariant tr := by
  rw [xor2]
  exact mkXor_Invariant (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem mkXor_pub {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (mkXor args).Publishable tr := mkXor_publishable h

/-- **The core of `alive`**: a publishable hash of `k ⊕ na ⊕ nb` (a fresh key `k`, a fresh public `na`,
    a public `nb`) comes from a responder that logged `Response(k)`. -/
theorem response_of_hash {tr : ProofTrace} (htr : tr.Invariant) {na k nb : Bytes}
    (hna : na.Publishable tr) (hnaf : isFresh na = true) (hk : ltk k tr) (hkf : isFresh k = true)
    (hnb : nb.Publishable tr) (hnbn : IsNormal sig nb) (hm : (h(xor(xor(k, na), nb))).Publishable tr) :
    responseOf k tr.erase := by
  have hd := bytes_disjoint
  have gna := good_fresh hd hnaf
  have gk := good_fresh hd hkf
  have gnb := good hd hnbn
  have gkna := mkXor_good (l := [k, na]) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)
  rw [hh, xor2, xor2] at hm
  rcases hash_inv hm with hs | ⟨k', na', nb', he, u, hu⟩
  · -- the sum is publishable: so is `k`
    exfalso
    have hsum := mkXor_pub (args := [mkXor [mkXor [k, na], nb], na, nb]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl) <;> assumption)
    have gs := mkXor_good (l := [mkXor [k, na], nb]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)
    apply ltk_not_pub hk
    refine pub_of_count hsum ?_
    rw [count_xorArgs_mkXor (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl) <;> assumption)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
    rw [count_xor2 gkna gnb, count_xor2 gk gna, count_fresh hd hnaf, count_fresh hd hkf]
    by_cases h1 : na = k <;> simp [h1] <;> omega
  · -- a responder's sum: its key is `k`
    have hst := stored_inv htr (f := LFact.user (Fact.State_112111211 k' nb' na')) hu
    obtain ⟨hk', hnb', hna', hk'f, hnb'f, gna', hresp⟩ := hst
    have hle : tr.prefix u ≤ tr := Trace.prefix_le tr u
    have hk'' := ltk_later hle hk'
    have hnb'' := pub_later hle hnb'
    have hna'' := pub_later hle hna'
    by_cases hkk : k = k'
    · rw [hkk]
      exact responseOf_later (prefix_erase_le tr u) hresp
    exfalso
    have gk' := good_fresh hd hk'f
    have gnb' := good_fresh hd hnb'f
    have gk'nb' := mkXor_good (l := [k', nb']) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)
    rw [xor2, xor2] at he
    have hcnt := fun x => congrArg (fun v => (xorArgs v).count x) he
    have hsum := mkXor_pub (args := [na, nb, na', nb']) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl | rfl) <;> assumption)
    apply ltk_not_pub hk
    refine pub_of_count hsum ?_
    rw [count_xorArgs_mkXor (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl | rfl) <;> assumption)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
    have hx := hcnt k
    rw [count_xor2 gkna gnb, count_xor2 gk gna, count_xor2 gk'nb' gna', count_xor2 gk' gnb',
      count_fresh hd hnaf, count_fresh hd hkf, count_fresh hd hk'f, count_fresh hd hnb'f] at hx
    rw [count_fresh hd hnaf, count_fresh hd hnb'f]
    have hk'k : ¬ k' = k := fun h => hkk h.symm
    simp only [hk'k, ↓reduceIte] at hx
    by_cases h1 : na = k <;> by_cases h2 : nb' = k <;> simp only [h1, h2, ↓reduceIte] at hx ⊢ <;> omega

/-! ## The rules keep the invariant -/

/-- A rule without outputs whose conclusions' invariants follow from its premises'. -/
theorem pass_ok (r : Rule Fact Action) (hout : ∀ σ fr, r.outs σ fr = [])
    (hconc : ∀ σ fr (tr tr' : ProofTrace), tr ≤ tr' →
      (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
      ∀ c ∈ r.concs σ fr, FactInv.inv c tr') :
    RuleInv r (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨?_, fun tr' hle _ _ => ⟨hconc σ fr tr tr' hle hprems, by simp [hout]⟩⟩
  rw [eventInv_mkInstance]
  intro a _
  trivial⟩

set_option hygiene false in
/-- A rule whose conclusions have the invariant of its first premise (or a trivial one). -/
macro "pass " R:ident : tactic => `(tactic| (
  refine pass_ok _ (fun _ _ => rfl) ?_
  intro σ fr tr tr' hle hp c hc
  simp only [$R:ident, List.mem_cons, List.not_mem_nil, or_false] at hc
  all_goals first
    | (have h0 := prem_k hp 0 rfl
       simp only [Prem.fact, stateInv_user] at h0
       repeat' (first | (rcases hc with rfl | hc) | subst hc)
       all_goals first | trivial | exact FactInv.inv_later _ tr tr' hle h0)
    | (repeat' (first | (rcases hc with rfl | hc) | subst hc)
       all_goals trivial)))

theorem newk_ok : RuleInv newk_0_ (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newk_0_, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newk_0_]⟩⟩
  intro c hc
  simp only [newk_0_, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨hi, hl⟩⟩

theorem newna_ok : RuleInv newna_0_1111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newna_0_1111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newna_0_1111]⟩⟩
  intro c hc
  simp only [newna_0_1111, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨ltk_later hle h, pub_label hi hl⟩⟩

theorem outna_ok : RuleInv outna_0_111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, outna_0_111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [outna_0_111111, List.mem_singleton] at hc
    subst hc
    exact ⟨ltk_later hle h.1, pub_later hle h.2⟩
  · intro m hm
    simp only [outna_0_111111, List.mem_singleton] at hm
    subst hm
    exact pub_later hle h.2⟩

theorem inmnb_ok : RuleInv inmnb_0_1111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  have h3 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user, stateInv_In] at h h3
  have hm := tuple_args_publishable sig_known rfl h3 (by simp) σ.«m.1» (by simp)
  have hnb := tuple_args_publishable sig_known rfl h3 (by simp) σ.«nb.1» (by simp)
  refine ⟨by simp [eventInv_mkInstance, inmnb_0_1111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inmnb_0_1111111]⟩⟩
  intro c hc
  simp only [inmnb_0_1111111, List.mem_singleton] at hc
  subst hc
  exact ⟨ltk_later hle h.1, pub_later hle h.2, pub_later hle hm, pub_later hle hnb⟩⟩

/-- **The initiator's check**: if it holds, `Response(k)` was logged. -/
theorem check_ok : RuleInv ifhknanbm_0_11111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf htr _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, hna, hm, hnb⟩ := h
  refine ⟨by simp [eventInv_mkInstance, ifhknanbm_0_11111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [ifhknanbm_0_11111111]⟩⟩
  intro c hc
  simp only [ifhknanbm_0_11111111, List.mem_singleton] at hc
  subst hc
  intro he
  rw [← he] at hm
  exact responseOf_later (Trace.erase.mono _ _ hle)
    (response_of_hash htr hna hwf.2.1 hk hwf.1 hnb hwf.2.2.2 hm)⟩

theorem inna_ok : RuleInv inna_0_1121 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  have h2 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user, stateInv_In] at h h2
  refine ⟨by simp [eventInv_mkInstance, inna_0_1121, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inna_0_1121]⟩⟩
  intro c hc
  simp only [inna_0_1121, List.mem_singleton] at hc
  subst hc
  exact ⟨ltk_later hle h, pub_later hle h2⟩⟩

theorem newnb_ok : RuleInv newnb_0_11211 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newnb_0_11211, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newnb_0_11211]⟩⟩
  intro c hc
  simp only [newnb_0_11211, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨ltk_later hle h.1, pub_label hi hl, pub_later hle h.2⟩⟩

/-- **`Response(k)`**: its state records the event and the freshness of the key and the nonce. -/
theorem response_ok : RuleInv eventResponsek_0_11211121 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, eventResponsek_0_11211121, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [eventResponsek_0_11211121]⟩⟩
  intro c hc
  simp only [eventResponsek_0_11211121, List.mem_singleton] at hc
  subst hc
  exact ⟨ltk_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2, hwf.1, hwf.2.1,
    good bytes_disjoint hwf.2.2, actionAt_of_logged hlog (List.mem_singleton.2 rfl)⟩⟩

/-- **The response `<h(k ⊕ nb ⊕ na), nb>`**: the hash predicate holds, as its state is stored. -/
theorem out_ok : RuleInvP outhknbnanb_0_112111211 (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  have hl1 : hs.length = 1 := by rw [hlen]; simp [outhknbnanb_0_112111211]
  match hs, hl1 with
  | [u], _ =>
  have hu := prem_k hst 0 rfl
  simp only [Prem.fact] at hu
  refine ⟨by simp [eventInv_mkInstance, outhknbnanb_0_112111211, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [outhknbnanb_0_112111211, FactInv.inv], ?_⟩⟩
  intro o ho
  simp only [outhknbnanb_0_112111211, List.mem_singleton] at ho
  subst ho
  have hk := ltk_later hle h.1
  have hnb := pub_later hle h.2.1
  have hna := pub_later hle h.2.2.1
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, hnb⟩
  rw [hh]
  exact hash_publishable (xor_Invariant (xor_Invariant hk.1 hnb.1) hna.1) trivial
    ⟨σ.«k.1», σ.«na.2», σ.«nb.2», rfl, Stored.later (Trace.erase.mono _ _ hle) ⟨u, hu⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, RuleInv.toP (by pass Init)⟩
  · exact ⟨_, newk_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1)⟩
  · exact ⟨_, RuleInv.toP (by pass p_1_1)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_11)⟩
  · exact ⟨_, RuleInv.toP (by pass Initiator_0_111)⟩
  · exact ⟨_, newna_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass eventChallengena_0_11111)⟩
  · exact ⟨_, outna_ok.toP⟩
  · exact ⟨_, inmnb_ok.toP⟩
  · exact ⟨_, check_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass ifhknanbm_1_11111111)⟩
  · exact ⟨_, RuleInv.toP (by pass eventAlivenak_0_111111111)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1111111111)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_111111112)⟩
  · exact ⟨_, RuleInv.toP (by pass Responder_0_112)⟩
  · exact ⟨_, inna_ok.toP⟩
  · exact ⟨_, newnb_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass ifnazero_0_112111)⟩
  · exact ⟨_, RuleInv.toP (by pass ifnazero_1_112111)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1121111)⟩
  · exact ⟨_, RuleInv.toP (by pass eventNeqForExecnazero_0_1121112)⟩
  · exact ⟨_, response_ok.toP⟩
  · exact ⟨_, out_ok⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1121112111)⟩

/-! ## The lemma -/

#sapicf_origin_kit

attribute [local simp] Init newk_0_ p_0_1 p_1_1 p_0_11 Initiator_0_111 newna_0_1111 eventChallengena_0_11111 outna_0_111111 inmnb_0_1111111 ifhknanbm_0_11111111 ifhknanbm_1_11111111 eventAlivenak_0_111111111 p_0_1111111111 p_0_111111112 Responder_0_112 inna_0_1121 newnb_0_11211 ifnazero_0_112111 ifnazero_1_112111 p_0_1121111 eventNeqForExecnazero_0_1121112 eventResponsek_0_11211121 outhknbnanb_0_112111211 p_0_1121112111

/-- **`alive`**: `Alive(na, k)` is logged after the initiator's check `Pred_Eq(h(k ⊕ na ⊕ nb), m)`,
    which holds (restriction `predicate_eq`), so the check's state gives `Response(k)`. -/
theorem alive_proof : alive := by
  intro tr h _ hres x y i hi
  obtain ⟨heq, -⟩ := hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  rw [hes_eq] at hi heq
  obtain ⟨pA, rA, σA, hsA, hA, rfl, haA⟩ := act_step trace_disjoint hes hi
  rule_cases mem_rules hA.mem at haA
  simp only [eventAlivenak_0_111111111, List.mem_singleton, Action.Alive.injEq] at haA
  obtain ⟨-, rfl⟩ := haA
  obtain ⟨u, -, hu, -⟩ := step_prem hA 0 rfl
  obtain ⟨pC, σC, hsC, hC, rfl, hk, hna, hm, hnb⟩ := origin_State_111111111 hes hu
  have he := heq _ _ _ (step_act trace_disjoint hC 0 rfl)
  have hs : h(xor(xor(σA.«k.1», σA.«na.1»), σA.«nb.1»)) = σA.«m.1» →
      responseOf σA.«k.1» (trP.prefix (pC.length + ifhknanbm_0_11111111.nFresh + 1 + 0)).erase :=
    stored_inv hinv (f := LFact.user (Fact.State_111111111 σA.«k.1» σA.«na.1» σA.«m.1» σA.«nb.1»))
      (by rw [hes_eq]; exact build_at_st trace_disjoint hu)
  obtain ⟨j, hj⟩ := hs (by rw [← hk, ← hna, ← hnb, ← hm]; exact he)
  rw [Trace.erase_prefix] at hj
  exact ⟨j, (actionAt_prefix hj).2⟩

end CRXOR

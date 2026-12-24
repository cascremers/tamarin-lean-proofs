/-
  The pilot of design document §16 (step 3): the lemmas of `examples/Tutorial.spthy` that
  Tamarin verifies for all traces, proven with Bob DyLean's methodology.

  A client generates a key `k` and sends `aenc(<'1', k>, pk(ltkS))` to a server `S`, which
  answers `h(k)`. The labels and usages:
  * a long-term key of `A` is known to `A`: its label is corrupt once `LtkReveal(A)` is
    logged; its usage records `A`;
  * the client's `k` has `S`'s label, and a usage that makes `h(k)` a commitment and
    records `S`;
  * under `S`'s key, an honest encryption carries `<'1', k>` with such a `k`;
  * `h(k)` may be published once `AnswerRequest(S', k)` is logged for the server `S'`
    that `k`'s usage records. When the client receives `h(k)`, either `k` is known to the
    attacker (then `S` is corrupt) or that server answered.
-/
import Distribution.examples.Tutorial.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace Tutorial

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Proof traces -/

#tamarin_proof_traces

/-! ## Labels, usages and the predicates of the message algebra -/

/-- The label of `A`'s long-term keys: corrupt once `LtkReveal(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkReveal A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "TutorialLtk", tag := "", data := some A }

def keyUsage (S : Bytes) : Usage := { type := "TutorialKey", tag := "", data := some S }

instance preds : AppPreds where
  encPred u m tr := ∀ A, u = ltkUsage A →
    ∃ k, m = node "pair" [pub "1", k] ∧ k.WellFormed tr ∧ k.HasUsage (keyUsage A) tr
  signPred _ _ _ := False
  commit u := u.type = "TutorialKey"
  hashPred x tr := ∃ S i, ActionAt tr.erase i (LAction.user (Action.AnswerRequest S x)) ∧
    x.HasUsage (keyUsage S) tr

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h A hA
    obtain ⟨k, rfl, hwf, hk⟩ := h A hA
    exact ⟨k, rfl, Bytes.WellFormed.mono k tr1 tr2 hle hwf, Bytes.HasUsage.mono k _ tr1 tr2 hwf hle hk⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by
    intro _ _ _ x tr1 tr2 hwf hle ⟨S, i, hi, hu⟩
    exact ⟨S, i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi, Bytes.HasUsage.mono x _ tr1 tr2 hwf hle hu⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The facts: long-term keys of `A` (and their public keys) have `A`'s label and usage;
    `Client_1(S, k)` holds a `k` with `S`'s label and the commitment usage for `S`. -/
instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | .Pk A p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | .Client_1 S k => k.Invariant tr ∧ k.label tr = ltkLabel S ∧ k.HasUsage (keyUsage S) tr
  inv_later := by
    intro f tr1 tr2 hle h
    have lift : ∀ l : Bytes, ∀ L u, l.Invariant tr1 ∧ l.label tr1 = L ∧ l.HasUsage u tr1 →
        l.Invariant tr2 ∧ l.label tr2 = L ∧ l.HasUsage u tr2 := by
      intro l L u ⟨hi, hl, hu⟩
      have hwf := Bytes.wellFormed_of_invariant l tr1 hi
      exact ⟨Bytes.Invariant.mono_fast l tr1 tr2 hle hi, by rw [← Bytes.label.mono l tr1 tr2 hle hwf]; exact hl,
        Bytes.HasUsage.mono l u tr1 tr2 hwf hle hu⟩
    cases f with
    | Ltk A l => exact lift l _ _ h
    | Pk A p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift l _ _ h⟩
    | Client_1 S k => exact lift k _ _ h

/-- The actions: when the client logs `SessKeyC(S, k)`, the server `S` answered `k`, or `S`
    is corrupt; `k` has `S`'s label. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SessKeyC S k =>
      ((∃ i, ActionAt tr.erase i (LAction.user (Action.AnswerRequest S k))) ∨ (ltkLabel S).IsCorrupt tr.erase) ∧
      k.Invariant tr ∧ k.label tr = ltkLabel S
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

theorem keyUsage_inj {A B : Bytes} (h : keyUsage A = keyUsage B) : A = B := by
  simp only [keyUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  rule_split Register_pk
  · exact lift3 hle (hfr 0 (by decide))
  · exact ⟨fr[0], app_free sig_known rfl (by decide), lift3 hle (hfr 0 (by decide))⟩⟩

theorem getpk_ok : RuleInv Get_pk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  rule_split Get_pk
  have hp := hprems (Prem.persistent (LFact.user (Fact.Pk σ.A σ.pk))) (by simp [Get_pk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨l, hpk, hl, -, -⟩ := hp
  rw [hpk]
  exact pk_publishable (Bytes.Invariant.mono_fast l tr tr' hle hl)⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  rule_split Reveal_ltk
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltk))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkReveal σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

/-- `Client_1`'s output `aenc(<'1', k>, pk(l))` is publishable: an honest encryption for `S`,
    or `S` is corrupt and the message is publishable. -/
theorem client1_out {S k l : Bytes} {tr : ProofTrace}
    (hk : k.Invariant tr ∧ k.label tr = ltkLabel S ∧ k.HasUsage (keyUsage S) tr)
    (hl : l.Invariant tr ∧ l.label tr = ltkLabel S ∧ l.HasUsage (ltkUsage S) tr) :
    (node "aenc" [node "pair" [pub "1", k], node "pk" [l]]).Publishable tr := by
  obtain ⟨hki, hkl, hku⟩ := hk
  obtain ⟨hli, hll, hlu⟩ := hl
  have hpub1 := pub_publishable "1" tr
  have hmi : (node "pair" [pub "1", k]).Invariant tr :=
    (node_Invariant _ _ _).2 ⟨by simp [hpub1.1, hki], trivial⟩
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hmi, (pk_publishable hli).1], ?_⟩,
    by rw [node_label]; exact Label.canFlow_refl _ _⟩
  rw [shape_aenc_eq]
  simp only [invExtra, pkKey?_node]
  refine ⟨⟨Bytes.wellFormed_of_invariant l tr hli, ?_⟩, .inr (pk_publishable hli)⟩
  by_cases hc : (ltkLabel S).CanFlow Label.pub tr.erase
  · right
    have hkp : k.Publishable tr := ⟨hki, by rw [hkl]; exact hc⟩
    exact node_publishable (by simp [hpub1, hkp])
  · left
    refine ⟨?_, ?_⟩
    · rw [node_label, labelRule_pair, hll, hkl, pub, Literal.literalToBytes.label]
      intro trL _ hcor
      simp only [Label.isCorrupt_meet, Label.isCorrupt_pub, and_true, true_and]
      exact hcor
    · intro A hA
      have hu : l.usage tr = ltkUsage S := by
        rcases hlu with h | h
        · exact h
        · exact absurd (by rw [← hll]; exact h) hc
      rw [hu] at hA
      obtain rfl := ltkUsage_inj hA
      exact ⟨k, rfl, Bytes.wellFormed_of_invariant k tr hki, hku⟩

theorem client1_ok : RuleInv Client_1 (fun σ _ => (fun _ => ltkLabel σ.S, keyUsage σ.S)) := ⟨by
  rule_split Client_1
  · exact lift3 hle (hfr 0 (by decide))
  · have hp := hprems (Prem.persistent (LFact.user (Fact.Pk σ.S σ.pkS))) (by simp [Client_1])
    simp only [Prem.fact, stateInv_user] at hp
    obtain ⟨l, hpk, hl⟩ := hp
    rw [app_free sig_known rfl (by decide), pair_node sig_known rfl, hpk]
    exact client1_out (lift3 hle (hfr 0 (by decide))) (lift3 hle hl)⟩

theorem client2_ok : RuleInv Client_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  rule_split Client_2
  have h1 := hprems (Prem.linear (LFact.user (Fact.Client_1 σ.S σ.k))) (by simp [Client_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hki, hkl, hku⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In h(σ.k))) (by simp [Client_2])
  simp only [Prem.fact, stateInv_In] at h2
  rw [app_free sig_known rfl (by decide)] at h2
  refine ⟨?_, hki, hkl⟩
  rcases hku with hu | hu
  · obtain ⟨hhi, -⟩ := h2
    rw [node_Invariant, shape_hash_eq] at hhi
    have hx := hhi.2 (by rw [hu]; rfl)
    rcases hx with ⟨-, hf⟩ | ⟨S', i, hi, hu'⟩
    · exact .inr (corrupt_of_canFlow (by rw [← hkl]; exact hf))
    · rcases hu' with hu' | hu'
      · rw [hu] at hu'; obtain rfl := keyUsage_inj hu'; exact .inl ⟨i, hi⟩
      · exact .inr (corrupt_of_canFlow (by rw [← hkl]; exact hu'))
  · exact .inr (corrupt_of_canFlow (by rw [← hkl]; exact hu))⟩

/-- `Serv_1`'s output `h(snd(adec(request, ltkS)))` is publishable, once the server logged
    `AnswerRequest(S, snd(adec(request, ltkS)))`: if `S` is corrupt, the attacker could
    compute it; if the request is an honest encryption for `S`, the hash is a commitment
    that the server answered; otherwise its argument is publishable or a destructor node. -/
theorem serv1_out {S ltkS request : Bytes} {tr : ProofTrace}
    (hl : ltkS.Invariant tr ∧ ltkS.label tr = ltkLabel S ∧ ltkS.HasUsage (ltkUsage S) tr)
    (hreq : request.Publishable tr)
    (hans : ∃ i, ActionAt tr.erase i
      (LAction.user (Action.AnswerRequest S snd(adec(request, ltkS))))) :
    h(snd(adec(request, ltkS))).Publishable tr := by
  obtain ⟨hli, hll, hlu⟩ := hl
  rw [app_free sig_known rfl (by decide)]
  by_cases hc : (ltkLabel S).CanFlow Label.pub tr.erase
  · have hlp : ltkS.Publishable tr := ⟨hli, by rw [hll]; exact hc⟩
    refine node_publishable ?_
    simp only [List.mem_singleton, forall_eq]
    refine app_publishable sig_known _ _ ?_
    simp only [List.mem_singleton, forall_eq]
    exact app_publishable sig_known _ _ (by simp [hreq, hlp])
  have hu : ltkS.usage tr = ltkUsage S := by
    rcases hlu with h | h
    · exact h
    · exact absurd (by rw [← hll]; exact h) hc
  rcases app_adec sig_known rfl request ltkS with ⟨m, hrq, hd⟩ | hd
  · have hri := hreq.1
    rw [hrq, node_Invariant, shape_aenc_eq] at hri
    obtain ⟨hargs, hx⟩ := hri
    simp only [invExtra, pkKey?_node] at hx
    have hmi : m.Invariant tr := hargs m (by simp)
    rw [hd] at hans ⊢
    rcases hx.1.2 with ⟨-, hpred⟩ | hpm
    · obtain ⟨k, rfl, -, hku⟩ := hpred S hu
      have hki : k.Invariant tr := ((node_Invariant _ _ _).1 hmi).1 k (by simp)
      rcases app_snd sig_known rfl (node "pair" [pub "1", k]) with ⟨x, z, hxz, hy | hy⟩ | hy
      · obtain ⟨-, he⟩ := node_inj hxz
        simp only [List.cons.injEq, and_true] at he
        rw [hy, ← he.1]
        exact node_publishable (by simp [pub_publishable])
      · obtain ⟨-, he⟩ := node_inj hxz
        simp only [List.cons.injEq, and_true] at he
        rw [hy, ← he.2] at hans ⊢
        rcases hku with hku | hku
        · obtain ⟨i, hi⟩ := hans
          exact hash_publishable hki (by rw [hku]; rfl) ⟨S, i, hi, .inl hku⟩
        · exact node_publishable (by simp only [List.mem_singleton, forall_eq]; exact ⟨hki, hku⟩)
      · rw [hy]
        exact node_publishable (by
          simp only [List.mem_singleton, forall_eq]
          exact destructor_publishable (by decide) rfl (by simp [hmi]))
    · exact node_publishable (by
        simp only [List.mem_singleton, forall_eq]
        exact app_publishable sig_known _ _ (by simp only [List.mem_singleton, forall_eq]; exact hpm))
  · rw [hd]
    rcases app_snd sig_known rfl (node "adec" [request, ltkS]) with ⟨x, z, hxz, -⟩ | hy
    · exact absurd (node_inj hxz).1 (by decide)
    · rw [hy]
      have hdi := (destructor_publishable (tr := tr) (f := "adec") (args := [request, ltkS]) (by decide) rfl
        (by simp [hreq.1, hli])).1
      exact node_publishable (by
        simp only [List.mem_singleton, forall_eq]
        exact destructor_publishable (by decide) rfl (by simp [hdi]))

theorem serv1_ok : RuleInv Serv_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  rule_split Serv_1
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.S σ.ltkS))) (by simp [Serv_1])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.linear (LFact.In σ.request)) (by simp [Serv_1])
  simp only [Prem.fact, stateInv_In] at h2
  exact serv1_out (lift3 hle h1) (Bytes.Publishable.mono_fast _ tr tr' hle h2)
    (actionAt_of_logged hlog (by simp [Serv_1]))⟩

/-! ## The invariant on every reachable trace, and the lemmas -/

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, getpk_ok⟩
  · exact ⟨_, reveal_ok⟩
  · exact ⟨_, client1_ok⟩
  · exact ⟨_, client2_ok⟩
  · exact ⟨_, serv1_ok⟩

/-- **Every reachable trace of the Tutorial has a proof trace with the invariant.** -/
theorem has_invariant {tr : ExecTrace} (h : tr.Reachable transition) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant :=
  reachable_invariant' rules rules_ok tr h

/-- The invariant of `SessKeyC(S, k)`, at the prefix where it was logged. -/
theorem sessKeyC_inv {tr : ExecTrace} (h : tr.Reachable transition) {S k : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.SessKeyC S k))) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant ∧
      ∃ acts, ActInv.inv (Action.SessKeyC S k) acts (trP.prefix i) := by
  obtain ⟨trP, rfl, hinv⟩ := has_invariant h
  obtain ⟨ri, hri, hmem⟩ := hi
  exact ⟨trP, rfl, hinv, _, Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem⟩

/-- **`Client_auth`**, proven with Bob DyLean's methodology. -/
theorem client_auth : Client_auth := by
  intro tr h _ _ S k i hi
  obtain ⟨trP, rfl, -, -, hor, -, -⟩ := sessKeyC_inv h hi
  rw [Trace.erase_prefix] at hor
  rcases hor with ⟨j, hj⟩ | ⟨r, hr⟩
  · exact .inl ⟨j, (actionAt_prefix hj).2⟩
  · obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
    exact .inr ⟨r, hr', hlt⟩

/-- **`Client_session_key_secrecy`**, proven with Bob DyLean's methodology: `K(k)` makes `k`
    publishable, so its label, `S`'s, is corrupt. -/
theorem client_session_key_secrecy : Client_session_key_secrecy := by
  intro tr h _ _ ⟨S, k, i, j, hi, hj, hno⟩
  obtain ⟨trP, rfl, hinvP, -, -, hki, hkl⟩ := sessKeyC_inv h hi
  obtain ⟨rj, hrj, hmj⟩ := hj
  have hkp : k.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinvP hrj _ hmj
  have e1 := Bytes.label.mono k _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant k _ hki)
  have e2 := Bytes.label.mono k _ _ (Trace.prefix_le trP j)
    (Bytes.wellFormed_of_invariant k _ hkp.1)
  have hflow := hkp.2
  rw [e2, ← e1, hkl] at hflow
  obtain ⟨r, hr⟩ := hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j)) (Label.isCorrupt_pub _)
  exact hno ⟨r, hr⟩

/-- `SessKeyC(S, k)` is logged once: it consumes the linear `Client_1(S, k)`, which only the
    step of `Client_1` that generated `k` stores. -/
theorem sessKeyC_unique (hd : TraceDisjoint Fact Action) {tr : ExecTrace} (hr : tr.Reachable transition)
    (hlin : Linear Action tr) {S k : Bytes} {a b : Nat}
    (ha : ActionAt tr a (LAction.user (Action.SessKeyC S k)))
    (hb : ActionAt tr b (LAction.user (Action.SessKeyC S k))) : a = b := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  have key : ∀ x, ActionAt (build es) x (LAction.user (Action.SessKeyC S k)) →
      ∃ ri h, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some h ∧
        es[h]? = some (.st (.user (Fact.Client_1 S k))) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Register_pk] at hact
    · simp [Get_pk] at hact
    · simp [Reveal_ltk] at hact
    · simp [Client_1] at hact
    · simp only [Client_2, List.mem_singleton, Action.SessKeyC.injEq] at hact
      obtain ⟨rfl, rfl⟩ := hact
      have hl2 : hs.length = 2 := by have := hstep.checks.1; simpa [Client_2] using this
      match hs, hl2 with
      | [h1, h2], _ =>
        refine ⟨_, h1, hri, by simp [Rule.instAt, mkInstance, Client_2, Prem.isLinear], ?_⟩
        exact (hstep.prem (Prem.linear (.user (Fact.Client_1 σ.S σ.k)), h1) (by simp [Client_2])).2
    · simp [Serv_1] at hact
  have st : ∀ h, es[h]? = some (.st (.user (Fact.Client_1 S k))) → ∃ t, k = freshValue t 32 ∧ h = t + 2 := by
    intro h hh
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Register_pk, List.length_cons, List.length_nil] at hc hf
      match c, hc with
      | 0, _ => simp at hf
      | 1, _ => simp at hf
    · simp [Get_pk] at hc
    · simp [Reveal_ltk] at hc
    · simp only [Client_1, List.length_cons, List.length_nil] at hc hf
      obtain rfl : c = 0 := by omega
      simp only [List.getElem_cons_zero, Fact.Client_1.injEq] at hf
      refine ⟨pre.length, ?_, by simp [Client_1]⟩
      (rw [← hf.2]; try dsimp only [Client_1.k]; rw [freshVec_get _ _ 0 (by decide)])
      rfl
    · simp [Client_2] at hc
    · simp [Serv_1] at hc
  obtain ⟨ra, ha1, hra, hla, hta⟩ := key a ha
  obtain ⟨rb, hb1, hrb, hlb, htb⟩ := key b hb
  obtain ⟨ta, eka, rfl⟩ := st _ hta
  obtain ⟨tb, ekb, rfl⟩ := st _ htb
  obtain rfl : ta = tb := (freshValue_inj₂ (eka.symm.trans ekb)).1
  exact (hl a b 0 0 (ta + 2) ra rb hra hrb hla hlb).1

/-- **`Client_auth_injective`**: `Client_auth`, and the uniqueness of `SessKeyC(S, k)`. -/
theorem client_auth_injective : Client_auth_injective := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres S k i hi
  rcases client_auth tr h hlin hres S k i hi with ⟨a, ha⟩ | hr
  · exact .inl ⟨a, ha, fun j hj => sessKeyC_unique hd h hlin hi hj⟩
  · exact .inr hr

end Tutorial

/-
  Design document §16 (D70, D74): `test1`, `test2` and `test3` of
  `examples/experiments/verify_checksign_test.spthy`, proven with Bob DyLean's methodology, without
  hypotheses. The theory's equation `checksign(sign(m, k), pk(k)) = m` takes the message out of the
  builtin `sign`; it gives `sign` the role `recSig`, so `sign(m, k)` has the label of `m`, as
  `revealSign` (D74). The translation is unchanged.

  The labels: signing keys are never revealed (label `secret`, usage `SignKey`); the messages that
  `A_1` signs are public. The signature predicate says that a key of usage `SignKey` signs `m` only
  after `Create(m)`. A received `sign(m, k)` with `Pub_k(A, pk(k))` is a signature of an honest key,
  so `Create(m)` was logged; `test2` and `test3` reach it through their equality restrictions.
-/
import Distribution.examples.experiments.verify_checksign_test.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace SignTest

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels and predicates -/

def signU : Usage := { type := "SignKey", tag := "", data := none }

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := u = signU → ∃ j, ActionAt tr.erase j (LAction.user (Action.Create m))
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h hu
    obtain ⟨j, hj⟩ := h hu
    exact ⟨j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- An honest signing key. -/
def keyOk (k : Bytes) (tr : ProofTrace) : Prop :=
  isFresh k = true ∧ k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage signU tr

theorem keyOk_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyOk k tr1) : keyOk k tr2 :=
  ⟨h.1, lift3 hle h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Pub_k _ p => ∃ k, p = pk(k) ∧ keyOk k tr
    | .Priv_k _ k => keyOk k tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Pub_k _ p => obtain ⟨k, hp, hk⟩ := h; exact ⟨k, hp, keyOk_later hle hk⟩
    | Priv_k _ k => exact keyOk_later hle h

/-- A check of an honest signature on `m`: `A_1` created `m`. -/
def created (m : Bytes) (tr : ProofTrace) : Prop := ∃ j, ActionAt tr.erase j (LAction.user (Action.Create m))

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Pat_match_sign m => created m tr
    | .Verify m => (∀ a b, LAction.user (Action.Eq a b) ∈ acts → a = b) → created m tr
    | .Eq_sign m => (∀ a b, LAction.user (Action.Eq a b) ∈ acts → a = b) → created m tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## Terms -/

theorem sign_role : AppRoles.role "sign" = some .recSig := rfl

theorem hpk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_reserved sig_known rfl (by decide) (by decide)
theorem hsign (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_reserved sig_known rfl (by decide) (by decide)

/-- With the role `recSig`, a signature has its message's label (D74). -/
theorem sgn_pub {tr : ProofTrace} {m k : Bytes} (hm : m.Publishable tr) (hk : k.Invariant tr)
    (hp : AppPreds.signPred (k.usage tr) m tr ∨ k.Publishable tr) : (node "sign" [m, k]).Publishable tr :=
  ⟨(node_Invariant _ _ _).2 ⟨by simp [hm.1, hk], by rw [shape_sign_rec m k sign_role]; exact hp⟩,
    by rw [node_label, labelRule_sign_rec sign_role]; exact hm.2⟩

theorem sgn_inv {tr : ProofTrace} {m k : Bytes} (h : (node "sign" [m, k]).Publishable tr) :
    AppPreds.signPred (k.usage tr) m tr ∨ k.Publishable tr := by
  have hi := h.1
  rw [node_Invariant, shape_sign_rec m k sign_role] at hi
  exact hi.2

/-- A publishable signature with an honest key: its message was created. -/
theorem honest_sig {tr : ProofTrace} {m k : Bytes} (hs : (node "sign" [m, k]).Publishable tr) (hk : keyOk k tr) :
    created m tr := by
  rcases sgn_inv hs with hp | hp
  · rcases hk.2.2.2 with hu | hu
    · exact hp hu
    · have := corrupt_of_canFlow hu
      rw [hk.2.2.1] at this
      exact this.elim
  · have := corrupt_of_canFlow hp.2
    rw [hk.2.2.1] at this
    exact this.elim

/-! ## The rules keep the invariant -/

theorem reg_ok : RuleInvF Reg (fun _ _ => (fun _ => Label.secret, signU)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, Reg, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hk : keyOk fr[0] tr' := ⟨(hfresh 0 (by decide)).1, h0⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Reg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨fr[0], rfl, hk⟩
    · exact hk
  · intro o ho
    simp only [Reg, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable hk.2.1⟩

theorem a1_ok : RuleInvF A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Priv_k σ.A σ.k))) (by simp [A_1])
  simp only [Prem.fact, stateInv_user] at h
  have h : keyOk σ.k tr := h
  refine ⟨by simp [eventInv_mkInstance, A_1, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [A_1], ?_⟩⟩
  have hj : ∀ a ∈ A_1.actions σ fr, ActionAt tr'.erase tr.length (LAction.user a) :=
    fun a ha => actionAt_of_loggedAt hlog ha
  have h0 := lift3 hle (hfr 0 (by decide))
  have hm : fr[0].Publishable tr' := ⟨h0.1, by rw [h0.2.1]; exact Label.canFlow_refl _ _⟩
  have hk := keyOk_later hle h
  intro o ho
  simp only [A_1, List.mem_singleton] at ho
  subst ho
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hm, ?_⟩
  rw [hsign]
  exact sgn_pub hm hk.2.1 (.inl fun _ => ⟨tr.length, hj _ (by simp [A_1])⟩)⟩

theorem b1pm_ok : RuleInvF B_1_pattern_matching_sign (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪σ.m, sign(σ.m, σ.k)⟫)) (by simp [B_1_pattern_matching_sign])
  have hp := hprems (Prem.linear (LFact.user (Fact.Pub_k σ.A pk(σ.k)))) (by simp [B_1_pattern_matching_sign])
  simp only [Prem.fact, stateInv_In, stateInv_user] at hin hp
  have hp : ∃ k, pk(σ.k) = pk(k) ∧ keyOk k tr := hp
  obtain ⟨k, hpk', hk⟩ := hp
  rw [hpk, hpk] at hpk'
  obtain rfl : σ.k = k := by
    have := (node_inj hpk').2
    simp only [List.cons.injEq, and_true] at this
    exact this
  have hs := tuple_args_publishable sig_known rfl hin (by simp) sign(σ.m, σ.k) (by simp)
  rw [hsign] at hs
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [B_1_pattern_matching_sign], by simp [B_1_pattern_matching_sign]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_1_pattern_matching_sign, List.mem_singleton] at ha
  subst ha
  exact honest_sig hs hk⟩

theorem b1v_ok : RuleInvF B_1_verify (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪σ.m, σ.s⟫)) (by simp [B_1_verify])
  have hp := hprems (Prem.linear (LFact.user (Fact.Pub_k σ.A σ.pkA))) (by simp [B_1_verify])
  simp only [Prem.fact, stateInv_In, stateInv_user] at hin hp
  have hp : ∃ k, σ.pkA = pk(k) ∧ keyOk k tr := hp
  obtain ⟨k, hpk', hk⟩ := hp
  have hs := tuple_args_publishable sig_known rfl hin (by simp) σ.s (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [B_1_verify], by simp [B_1_verify]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_1_verify, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro heq
    have e := heq verify(σ.s, σ.m, σ.pkA) true() (by simp [B_1_verify])
    rcases app_verify sig_known rfl σ.s σ.m σ.pkA with ⟨k', hs', hp', -⟩ | hst
    · rw [hpk', hpk] at hp'
      obtain rfl : k = k' := by
        have := (node_inj hp').2
        simp only [List.cons.injEq, and_true] at this
        exact this
      rw [hs'] at hs
      exact honest_sig hs hk
    · rw [hst, app_reserved sig_known rfl (by decide) (by decide)] at e
      have := (node_inj e).1
      simp at this
  · trivial⟩

theorem b1s_ok : RuleInvF B_1_sign (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪σ.m, σ.s⟫)) (by simp [B_1_sign])
  have hp := hprems (Prem.linear (LFact.user (Fact.Pub_k σ.A pk(σ.k)))) (by simp [B_1_sign])
  simp only [Prem.fact, stateInv_In, stateInv_user] at hin hp
  have hp : ∃ k, pk(σ.k) = pk(k) ∧ keyOk k tr := hp
  obtain ⟨k, hpk', hk⟩ := hp
  rw [hpk, hpk] at hpk'
  obtain rfl : σ.k = k := by
    have := (node_inj hpk').2
    simp only [List.cons.injEq, and_true] at this
    exact this
  have hs := tuple_args_publishable sig_known rfl hin (by simp) σ.s (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [B_1_sign], by simp [B_1_sign]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_1_sign, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro heq
    have e := heq σ.s sign(σ.m, σ.k) (by simp [B_1_sign])
    rw [e, hsign] at hs
    exact honest_sig hs hk
  · trivial⟩

theorem b1pmc_ok : RuleInvF B_1_pattern_matching_checksign (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, B_1_pattern_matching_checksign, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [B_1_pattern_matching_checksign], by simp [B_1_pattern_matching_checksign]⟩⟩⟩

theorem b1c_ok : RuleInvF B_1_checksign (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, B_1_checksign, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [B_1_checksign], by simp [B_1_checksign]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, reg_ok⟩
  · exact ⟨_, a1_ok⟩
  · exact ⟨_, b1pm_ok⟩
  · exact ⟨_, b1v_ok⟩
  · exact ⟨_, b1s_ok⟩
  · exact ⟨_, b1pmc_ok⟩
  · exact ⟨_, b1c_ok⟩

/-! ## The lemmas -/

theorem created_full {trP : ProofTrace} {i : Nat} {m : Bytes} (h : created m (trP.prefix i)) :
    ∃ j, ActionAt trP.erase j (LAction.user (Action.Create m)) := by
  obtain ⟨j, hj⟩ := h
  rw [Trace.erase_prefix] at hj
  exact ⟨j, (actionAt_prefix hj).2⟩

theorem test1_proof : test1 := by
  intro tr h _ _ m i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hm, hc⟩ := act_inv hinv hi
  exact created_full hc

theorem test2_proof : test2 := by
  intro tr h _ hres m i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hc⟩ := act_inv hinv hi
  exact created_full (hc (fun x y hm => hres.1 x y i ⟨ri, hri, hm⟩))

theorem test3_proof : test3 := by
  intro tr h _ hres m i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hc⟩ := act_inv hinv hi
  exact created_full (hc (fun x y hm => hres.1 x y i ⟨ri, hri, hm⟩))

end SignTest

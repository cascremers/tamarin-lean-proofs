/-
  Design document §16, step 4 (D48): the lemma `message_authentication` of
  `manual/code/auth-signing.spthy` (the manual's message authentication by signatures),
  proven with Bob DyLean's methodology.

  `A` signs `<A, ~na>` with its long-term key and sends it; `B` checks the signature with
  `A`'s public key, through the restriction `Eq(verify(sig, m, pkA), true)`. The labels,
  usages and predicates:
  * a long-term key of `A` is known to `A`: its label is corrupt once `Reveal(A)` is logged;
    its usage is a signature key of `A`;
  * the signature predicate of `A`'s key: `Send(A, m)` was logged;
  * `Authentic(A, m)` holds only on condition that its sibling equality check passes: the
    restriction filters traces, not steps.
-/
import Distribution.manual.code.auth_signing.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace auth_signing

/-! ## Configuration (design document §16; to be generated, D49) -/

#tamarin_proof_traces

/-- The label of `A`'s long-term keys: corrupt once `Reveal(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def sigUsage (A : Bytes) : Usage := { type := "AuthSigningLtk", tag := "", data := some A }

theorem sigUsage_inj {A B : Bytes} (h : sigUsage A = sigUsage B) : A = B := by
  simp only [sigUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := ∀ A, u = sigUsage A → ∃ i, ActionAt tr.erase i (LAction.user (Action.Send A m))
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h A hA
    obtain ⟨i, hi⟩ := h A hA
    exact ⟨i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => A.Publishable tr ∧ l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (sigUsage A) tr
    | .Pk A p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (sigUsage A) tr
    | .St_A_1 .. => True
    | .St_B_1 .. => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk A l => exact ⟨Bytes.Publishable.mono_fast A tr1 tr2 hle h.1, lift3 hle h.2⟩
    | Pk A p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | St_A_1 => trivial
    | St_B_1 => trivial

/-- `Authentic(A, m)`: its rule instance has an equality check `Eq(v, t)` and `Honest(A)`;
    if the check passes, `A` sent `m`, or `A`'s key is revealed. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Authentic A m =>
      ∃ v t, LAction.user (Action.Eq v t) ∈ acts ∧ LAction.user (Action.Honest A) ∈ acts ∧
        (v = t → (∃ j, ActionAt tr.erase j (LAction.user (Action.Send A m))) ∨ (ltkLabel A).IsCorrupt tr.erase)
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, sigUsage σ.A)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨isPub_publishable hwf tr', h0⟩
    · exact ⟨fr[0], app_free sig_known rfl (by decide), h0⟩
  · intro m hm
    simp only [Register_pk, List.mem_singleton] at hm
    subst hm
    rw [app_free sig_known rfl (by decide)]
    exact pk_publishable h0.1⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨-, hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Reveal σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem send_ok : RuleInv A_1_send (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  refine ⟨by simp [eventInv_mkInstance, A_1_send, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [A_1_send])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hA, hl⟩ := hp
  have hA' := Bytes.Publishable.mono_fast _ tr tr' hle hA
  obtain ⟨hli, hll, hlu⟩ := lift3 hle hl
  obtain ⟨hni, hnl, -⟩ := lift3 hle (hfr 0 (by decide))
  have hna : fr[0].Publishable tr' := ⟨hni, by rw [hnl]; exact Label.canFlow_refl _ _⟩
  have hm : (node "pair" [σ.A, fr[0]]).Publishable tr' := node_publishable (by simp [hA', hna])
  refine ⟨fun c hc => by simp only [A_1_send, List.mem_singleton] at hc; subst hc; trivial, ?_⟩
  intro o ho
  simp only [A_1_send, List.mem_singleton] at ho
  subst ho
  (rw [pair_node sig_known rfl]; try dsimp only [A_1_send.m, A_1_send.na]; rw [pair_node sig_known rfl, app_free sig_known rfl (by decide)])
  refine node_publishable ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hm, sign_publishable hm.1 hli ?_⟩
  rcases hlu with hu | hu
  · left
    rw [hu]
    intro A hA
    obtain rfl := sigUsage_inj hA
    obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Send σ.A ⟪σ.A, fr[0]⟫) (List.mem_singleton.2 rfl)
    rw [pair_node sig_known rfl] at hi
    exact ⟨i, hi⟩
  · exact .inr ⟨hli, hu⟩⟩

theorem receive_ok : RuleInv B_1_receive (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.A σ.pkA))) (by simp [B_1_receive])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨l, hpk, hli, hll, hlu⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.m, σ.sig⟫)) (by simp [B_1_receive])
  simp only [Prem.fact, stateInv_In] at h2
  rw [pair_node sig_known rfl] at h2
  have hargs := node_args_publishable (f := "pair") (args := [σ.m, σ.sig]) (by decide) rfl (by decide) h2
  have hsig : σ.sig.Publishable tr := hargs _ (by simp)
  refine ⟨?_, fun tr' _ _ _ => ⟨fun c hc => by
    simp only [B_1_receive, List.mem_singleton] at hc; subst hc; trivial, by simp [B_1_receive]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_1_receive, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  refine ⟨verify(σ.sig, σ.m, σ.pkA), true(), by simp [B_1_receive],
    by simp [B_1_receive], ?_⟩
  intro hvt
  have ht : true() = node "true" [] := app_free sig_known rfl (by decide)
  rw [ht] at hvt
  have hcor : (l.label tr).CanFlow Label.pub tr.erase → (ltkLabel σ.A).IsCorrupt tr.erase := fun h =>
    corrupt_of_canFlow (by rw [← hll]; exact h)
  rcases app_verify sig_known rfl σ.sig σ.m σ.pkA with ⟨k, hs, hp, -⟩ | hv
  · rw [hpk] at hp
    obtain rfl : l = k := by have := (node_inj hp).2; simpa using this
    rw [hs] at hsig
    rcases sign_inv hsig with hpred | hkp
    · rcases hlu with hu | hu
      · rw [hu] at hpred
        obtain ⟨i, hi⟩ := hpred σ.A rfl
        exact .inl ⟨i, hi⟩
      · exact .inr (hcor hu)
    · exact .inr (hcor hkp.2)
  · rw [hv] at hvt
    exact absurd (node_inj hvt).1 (by decide)⟩

theorem st_ok_rules : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, reveal_ok⟩
  · exact ⟨_, send_ok⟩
  · exact ⟨_, receive_ok⟩

/-! ## The lemma -/

/-- **`message_authentication`**, proven with Bob DyLean's methodology: the invariant of
    `Authentic(b, m)` at the prefix where it was logged, with the restriction `Equality`
    applied to its sibling `Eq` check. -/
theorem message_authentication_proof : message_authentication := by
  intro tr h _ hres b m i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules st_ok_rules tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨v, t, hveq, hhon, himp⟩ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  have hvt : v = t := hres.1 v t i ⟨ri, hri, hveq⟩
  rw [Trace.erase_prefix] at himp
  rcases himp hvt with ⟨j, hj⟩ | ⟨r, hr⟩
  · obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj', hlt⟩
  · obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
    exact .inr ⟨b, r, hr', ⟨ri, hri, hhon⟩, hlt⟩

end auth_signing

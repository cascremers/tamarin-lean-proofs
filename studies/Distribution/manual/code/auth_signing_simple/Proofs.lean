/-
  Design document §16, step 4 (D51 batch): the lemma `message_authentication` of
  `manual/code/auth-signing-simple.spthy`, proven with Bob DyLean's methodology.

  `A` "signs" `<A, ~na>` by encrypting it under its private key, `aenc(<A, ~na>, ltkA)`; `B`
  accepts a message that matches this encryption under the key whose public key `A`
  registered. The theory has no reveal rule, so long-term keys are secret. The signature
  predicate of `A`'s key: `Send(A, m)` was logged. An encryption carries the signature
  predicate of its key's usage (design document §16), which authenticates `A`.
-/
import Distribution.manual.code.auth_signing_simple.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace auth_signing_simple

#tamarin_proof_traces

/-! ## Labels, usages and predicates -/

def sigUsage (A : Bytes) : Usage := { type := "AuthSigningSimpleLtk", tag := "", data := some A }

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

/-- Long-term keys are secret: the theory has no reveal rule. -/
instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk X l => X.Publishable tr ∧ l.Invariant tr ∧ l.label tr = Label.secret ∧ l.HasUsage (sigUsage X) tr
    | .Pk X p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = Label.secret ∧ l.HasUsage (sigUsage X) tr
    | .St_A_1 .. => True
    | .St_B_1 .. => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk X l => exact ⟨Bytes.Publishable.mono_fast X tr1 tr2 hle h.1, lift3 hle h.2⟩
    | Pk X p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | St_A_1 => trivial
    | St_B_1 => trivial

/-- `Authentic(A, m)`: `A` sent `m`. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Authentic A m => ∃ j, ActionAt tr.erase j (LAction.user (Action.Send A m))
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

/-- A secret label does not flow to `pub`. -/
theorem not_secret_pub {tr : ExecTrace} (h : Label.CanFlow Label.secret Label.pub tr) : False :=
  Label.not_isCorrupt_secret tr (corrupt_of_canFlow h)

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => Label.secret, sigUsage σ.X)) := ⟨by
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

theorem send_ok : RuleInv A_1_send (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  refine ⟨by simp [eventInv_mkInstance, A_1_send, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [A_1_send])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hA, hl⟩ := hp
  obtain ⟨hli, hll, hlu⟩ := lift3 hle hl
  obtain ⟨hni, hnl, -⟩ := lift3 hle (hfr 0 (by decide))
  have hna : fr[0].Publishable tr' := ⟨hni, by rw [hnl]; exact Label.canFlow_refl _ _⟩
  have hm : (node "pair" [σ.A, fr[0]]).Publishable tr' :=
    node_publishable (by simp [Bytes.Publishable.mono_fast _ tr tr' hle hA, hna])
  refine ⟨fun c hc => by simp only [A_1_send, List.mem_singleton] at hc; subst hc; trivial, ?_⟩
  intro o ho
  simp only [A_1_send, List.mem_singleton] at ho
  subst ho
  rw [pair_node sig_known rfl, app_free sig_known rfl (by decide)]
  refine aenc_sig_publishable hm hli (.inl ?_)
  rcases hlu with hu | hu
  · rw [hu]
    intro A hA
    obtain rfl := sigUsage_inj hA
    obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Send σ.A ⟪σ.A, fr[0]⟫)
      (List.mem_singleton.2 rfl)
    rw [pair_node sig_known rfl] at hi
    exact ⟨i, hi⟩
  · exact (not_secret_pub (by rw [← hll]; exact hu)).elim⟩

theorem receive_ok : RuleInv B_1_receive (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.A pk(σ.skA)))) (by simp [B_1_receive])
  simp only [Prem.fact, stateInv_user, app_free (f := "pk") sig_known rfl (by decide)] at h1
  obtain ⟨l, hpk, -, hll, hlu⟩ := h1
  obtain rfl : σ.skA = l := by have := (node_inj hpk).2; simpa using this
  have h2 := hprems (Prem.linear (LFact.In aenc(⟪σ.A, σ.na⟫, σ.skA))) (by simp [B_1_receive])
  simp only [Prem.fact, stateInv_In] at h2
  rw [app_free sig_known rfl (by decide), pair_node sig_known rfl] at h2
  refine ⟨?_, fun tr' _ _ _ => ⟨fun c hc => by
    simp only [B_1_receive, List.mem_singleton] at hc; subst hc; trivial, by simp [B_1_receive]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_1_receive, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  all_goals try trivial
  rw [pair_node sig_known rfl]
  rcases aenc_sig_inv h2 with hs | hkp
  · rcases hlu with hu | hu
    · rw [hu] at hs; exact hs σ.A rfl
    · exact (not_secret_pub (by rw [← hll]; exact hu)).elim
  · exact (not_secret_pub (by rw [← hll]; exact hkp.2)).elim⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, send_ok⟩
  · exact ⟨_, receive_ok⟩

/-! ## The lemma -/

/-- **`message_authentication`**, proven with Bob DyLean's methodology. -/
theorem message_authentication_proof : message_authentication := by
  intro tr h _ _ b m i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨j, hj⟩ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hj', hlt⟩

end auth_signing_simple

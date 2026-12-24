/-
  Design document §16 (D70): the lemma `Knows_Honest_Key_imp_Revoked` of
  `examples/related_work/AIF_Moedersheim_CCS10/Keyserver.spthy`, proven with Bob DyLean's
  methodology, without hypotheses.

  An honest client key `sk` has the label that is corrupt once `Revoked(sk)` is logged: it is only
  stored in the client's states, signs renewal requests (the signature predicate allows every
  signature), and is published by `Client_LeakKey`, which logs `Revoked(sk)`. The server's key is
  secret.
-/
import Distribution.examples.related_work.AIF_Moedersheim_CCS10.Keyserver.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace Keyserver

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := True
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The label of an honest client key `x`: corrupt once `Revoked(x)` is logged. -/
def revLabel (x : Bytes) : Label where
  IsCorrupt tr := ∃ r, ActionAt tr r (LAction.user (Action.Revoked x))
  isCorrupt_mono _ _ hle := fun ⟨r, hr⟩ => ⟨r, actionAt_later hle hr⟩

/-- An honest client key. -/
def clientKey (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = revLabel k ∧ k.HasUsage Usage.nothing tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .ServerSK k => k.Invariant tr
    | .ClientKey _ k => clientKey k tr
    | .AwaitConfirmation _ k => clientKey k tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact lift3 hle h
      | exact Bytes.Invariant.mono_fast _ _ _ hle h

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .HonestKey k => k.Invariant tr ∧ k.label tr = revLabel k
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := app_free sig_known rfl (by decide)
theorem hsign (m k : Bytes) : sign(m, k) = node "sign" [m, k] := app_free sig_known rfl (by decide)

/-! ## The rules keep the invariant -/

theorem serverKey_ok : RuleInv SetupServerKey (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, SetupServerKey, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [SetupServerKey, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0.1
    · trivial
  · intro o ho
    simp only [SetupServerKey, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable h0.1⟩

theorem honestKey_ok : RuleInv SetupHonestKey (fun _ _ => (fun x => revLabel x, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  have h0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [SetupHonestKey, List.mem_singleton] at ha
    subst ha
    exact ⟨h0.1, h0.2.1⟩
  have h0' := lift3 hle h0
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [SetupHonestKey, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0'
    · trivial
  · intro o ho
    simp only [SetupHonestKey, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable h0'.1⟩

theorem dishonestKey_ok : RuleInv SetupDishonestKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, SetupDishonestKey, ActInv.inv], fun _ _ _ _ => ⟨?_, by simp [SetupDishonestKey]⟩⟩
  intro c hc
  simp only [SetupDishonestKey, List.mem_singleton] at hc
  subst hc
  trivial⟩

theorem renew_ok : RuleInv Client_RenewKey (fun _ _ => (fun x => revLabel x, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.ClientKey σ.A σ.sk))) (by simp [Client_RenewKey])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : clientKey σ.sk tr := hk
  have h0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Client_RenewKey, List.mem_singleton] at ha
    subst ha
    exact ⟨h0.1, h0.2.1⟩
  have h0' := lift3 hle h0
  have hk' := lift3 hle hk
  have hreq : ⟪pub "renew", σ.A, pk(fr[0])⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨pub_publishable _ _, isPub_publishable hwf.1 tr', ?_⟩
    rw [hpk]
    exact pk_publishable h0'.1
  have hsig : sign(⟪pub "renew", σ.A, pk(fr[0])⟫, σ.sk).Publishable tr' := by
    rw [hsign]
    exact sign_publishable hreq.1 hk'.1 (.inl trivial)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Client_RenewKey, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0'
    · exact hk'
  · intro o ho
    simp only [Client_RenewKey, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hreq, hsig⟩⟩

theorem leak_ok : RuleInv Client_LeakKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hk := hprems (Prem.linear (LFact.user (Fact.AwaitConfirmation σ.request σ.sk))) (by simp [Client_LeakKey])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : clientKey σ.sk tr := hk
  refine ⟨by simp [eventInv_mkInstance, Client_LeakKey, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Client_LeakKey], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hk' := lift3 hle hk
  intro o ho
  simp only [Client_LeakKey, List.mem_singleton] at ho
  subst ho
  refine ⟨hk'.1, ?_⟩
  rw [hk'.2.1]
  exact fun trL hL _ => ⟨j, actionAt_later hL (hj _ (by simp [Client_LeakKey]))⟩⟩

theorem server_ok : RuleInv Server_RenewKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In ⟪⟪pub "renew", σ.A, σ.pkNew⟫, σ.requestSig⟫))
    (by simp [Server_RenewKey])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.ServerSK σ.skServer))) (by simp [Server_RenewKey])
  simp only [Prem.fact, stateInv_In] at h1
  simp only [Prem.fact, stateInv_user] at h2
  have h2 : σ.skServer.Invariant tr := h2
  have hr := tuple_args_publishable sig_known rfl h1 (by simp) σ.requestSig (by simp)
  refine ⟨by simp [eventInv_mkInstance, Server_RenewKey, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [Server_RenewKey, List.mem_singleton] at hc
    subst hc
    trivial
  · intro o ho
    simp only [Server_RenewKey, List.mem_singleton] at ho
    subst ho
    have hm : ⟪pub "confirm", σ.requestSig⟫.Publishable tr' :=
      tuple_pub (by simp) (by simp [pub_publishable, Bytes.Publishable.mono_fast _ _ _ hle hr])
    rw [hsign]
    exact sign_publishable hm.1 (Bytes.Invariant.mono_fast _ _ _ hle h2) (.inl trivial)⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, serverKey_ok⟩
  · exact ⟨_, honestKey_ok⟩
  · exact ⟨_, dishonestKey_ok⟩
  · exact ⟨_, renew_ok⟩
  · exact ⟨_, leak_ok⟩
  · exact ⟨_, server_ok⟩

/-! ## The lemma -/

/-- **`Knows_Honest_Key_imp_Revoked`**, proven with Bob DyLean's methodology: a known honest key
    has a corrupt label, so `Revoked(sk)` was logged. -/
theorem Knows_Honest_Key_imp_Revoked_proof : Knows_Honest_Key_imp_Revoked := by
  intro tr h _ _ sk i d ⟨hi, hd⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, -, -, hki, hkl⟩ := act_inv hinv hi
  obtain ⟨hkd, hc⟩ := known_corrupt hinv hd
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkd),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
  exact hc

end Keyserver

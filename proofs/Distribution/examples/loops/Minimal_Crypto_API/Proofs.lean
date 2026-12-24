/-
  Design document §16 (D70): the lemma `NewKey_secrecy` of `examples/loops/Minimal_Crypto_API.spthy`
  (a handle-based crypto coprocessor), proven with Bob DyLean's methodology, without hypotheses.
  (`MinimalCryptoAPIProofs.lean` proves it with the safety invariant, assuming `AttackerExact`.)

  `NewKey` generates a public handle and a secret key. `EncryptMsg` encrypts a known message under
  a stored key, `WrapKey` a stored key under another one: in both, the message's label flows to the
  key's (a known message flows to any label, a secret key to a secret key), so the encryptions are
  publishable and the keys stay secret.
-/
import Distribution.examples.loops.Minimal_Crypto_API.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Minimal_Crypto_API

#tamarin_proof_traces

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-- A stored key is secret. -/
instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Store _ k => k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage Usage.nothing tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Store h k => exact lift3 hle h

/-- `NewKey(h, k)`: the key is secret. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .NewKey _ k => k.Invariant tr ∧ k.label tr = Label.secret

#tamarin_proof_invariant

/-- The labels of a new handle (public) and key (secret). -/
def newLabels : Nat → (Bytes → Label) × Usage
  | 0 => (fun _ => Label.pub, Usage.nothing)
  | _ => (fun _ => Label.secret, Usage.nothing)

theorem newkey_ok : RuleInv NewKey (fun _ i => newLabels i) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [NewKey, List.mem_singleton] at ha
    subst ha
    exact ⟨h1.1, h1.2.1⟩
  intro tr' hle _ _
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [NewKey, List.mem_singleton] at hc
    subst hc
    exact lift3 hle h1
  · intro m hm
    simp only [NewKey, List.mem_singleton] at hm
    subst hm
    obtain ⟨hi, hl, -⟩ := lift3 hle h0
    have hp : fr[0].Publishable tr' := ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩
    exact hp⟩

theorem encrypt_ok : RuleInv EncryptMsg (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, EncryptMsg], ?_⟩
  intro tr' hle _ _
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Store σ.h σ.k))) (by simp [EncryptMsg])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.h, σ.m⟫)) (by simp [EncryptMsg])
  simp only [Prem.fact, stateInv_In] at h2
  have hm := Bytes.Publishable.mono_fast _ _ _ hle (tuple_args_publishable sig_known rfl h2 (by simp) σ.m (by simp))
  obtain ⟨hki, -, -⟩ := lift3 hle h1
  refine ⟨by simp [EncryptMsg], ?_⟩
  intro o ho
  simp only [EncryptMsg, List.mem_singleton] at ho
  subst ho
  rw [app_free sig_known rfl (by decide)]
  exact senc_publishable hm.1 hki (.inl ⟨fun trL hleL _ => hm.2 trL hleL (Label.isCorrupt_pub _), trivial⟩)⟩

theorem wrap_ok : RuleInv WrapKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, WrapKey], ?_⟩
  intro tr' hle _ _
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Store σ.h1 σ.k1))) (by simp [WrapKey])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Store σ.h2 σ.k2))) (by simp [WrapKey])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨hk1i, hk1l, -⟩ := lift3 hle h1
  obtain ⟨hk2i, hk2l, -⟩ := lift3 hle h2
  have hflow : (σ.k1.label tr').CanFlow (σ.k2.label tr') tr'.erase := by
    rw [hk1l, hk2l]; exact Label.canFlow_refl _ _
  refine ⟨by simp [WrapKey], ?_⟩
  intro o ho
  simp only [WrapKey, List.mem_singleton] at ho
  subst ho
  rw [app_free sig_known rfl (by decide)]
  exact senc_publishable hk1i hk2i (.inl ⟨hflow, trivial⟩)⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl
  · exact ⟨_, newkey_ok⟩
  · exact ⟨_, encrypt_ok⟩
  · exact ⟨_, wrap_ok⟩

/-- **`NewKey_secrecy`**, proven with Bob DyLean's methodology, without hypotheses. -/
theorem NewKey_secrecy_proof : NewKey_secrecy := by
  intro tr h _ _ ⟨i, j, hh, k, hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨hki, hkl⟩ : k.Invariant (trP.prefix i) ∧ k.label (trP.prefix i) = Label.secret :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  exact not_K_of_secret hinv hki hkl hj

end Minimal_Crypto_API

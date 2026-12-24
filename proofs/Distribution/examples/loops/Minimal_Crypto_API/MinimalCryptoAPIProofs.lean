/-
  Proof: the secrecy lemma `NewKey_secrecy` of `examples/loops/Minimal_Crypto_API.spthy`, a
  minimal key-management API. `NewKey` creates a handle and a key and publishes the handle,
  `EncryptMsg` encrypts a message under a stored key, and `WrapKey` encrypts one stored
  key under another. Tamarin proves the lemma with an auxiliary invariant over `KU`;
  here it follows from the safety invariant (`TamarinDyLean/ProtocolProofs/Secrecy.lean`), with all keys
  as the secrets.

  The proof assumes that DyLean's trace entries and values are disjoint (`TraceDisjoint`,
  `BytesDisjoint`) and that the attacker is the one the DSL builds (`AttackerExact`).

  Superseded under D70 (design document §10): this proof assumes `AttackerExact` (§17, item 3);
  `MinimalCryptoAPIDyLeanProofs.lean` proves the lemma with Bob DyLean's methodology, without hypotheses. Kept as
  an example of the safety invariant (§14).
-/
import Distribution.examples.loops.Minimal_Crypto_API.Theory
import TamarinDyLean.ProtocolProofs.Secrecy

open DY Tamarin

namespace Minimal_Crypto_API.Proofs

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

open Minimal_Crypto_API

/-- The signature has only the equations of pairs and symmetric encryption. -/
theorem sig_builtin : BuiltinOnly sig := .merge (.merge .pairing .symmetricEncryption) (.of_nil rfl)

/-- `Store(h, k)` comes from a step of `NewKey`: `h` and `k` are its fresh values. -/
theorem store_from {es : List (Entry Fact Action)} (hes : ReachableE rules es) {h : Nat} {a b : Bytes}
    (hh : es[h]? = some (.st (.user (Fact.Store a b)))) :
    ∃ pre σ hs, StepAt rules es pre NewKey σ hs ∧ a = freshValue (pre.length + 0) 32 ∧
      b = freshValue (pre.length + 1) 32 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  · simp only [NewKey, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Store.injEq] at hf
      exact ⟨pre, σ, hs, hstep, by (rw [← hf.1]; try dsimp only [NewKey.h, NewKey.k]; rw [freshVec_get _ _ 0 (by decide)]),
        by (rw [← hf.2]; try dsimp only [NewKey.h, NewKey.k]; rw [freshVec_get _ _ 1 (by decide)])⟩
  · simp [EncryptMsg] at hc
  · simp [WrapKey] at hc

/-- `NewKey_secrecy`, proven. The secrets are all keys created by `NewKey`. Everything sent
    is safe for them: `NewKey` sends its handle, a fresh value that is not a key
    (`StepAt.fresh_unique`); `EncryptMsg` and `WrapKey` encrypt under a stored key, which
    is secret; and the attacker's random values are other values. -/
theorem newKey_secrecy (ha : AttackerExact sig) :
    NewKey_secrecy := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  have hb : BytesDisjoint := bytes_disjoint
  intro tr hr _ _ ⟨i, j, h, k, hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  -- the secrets: the keys
  let Sec : Bytes → Prop := fun b =>
    ∃ (pre : List (Entry Fact Action)) (σ : NewKey.Vars) (hs : List Nat),
      StepAt rules es pre NewKey σ hs ∧ b = freshValue (pre.length + 1) 32
  have hSec : ∀ b, Sec b → FreshAt rules es b := by
    rintro b ⟨pre, σ, hs, hstep, rfl⟩; exact hstep.freshAt (by decide)
  -- `k` is a key
  have hk : Sec k := by
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl
    · simp only [NewKey, List.mem_singleton, Action.NewKey.injEq] at hact
      exact ⟨pre, σ, hs, hstep, by (rw [hact.2]; try dsimp only [NewKey.h, NewKey.k]; rw [freshVec_get _ _ 1 (by decide)])⟩
    · simp [EncryptMsg] at hact
    · simp [WrapKey] at hact
  refine not_K_of_safe (Prot := fun _ => True) hd ha hb sig_builtin rfl hes hSec (fun n m _ hn => ?_) hj hk
  rcases net_origin hes hn with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, ho', rfl⟩
  · exact Safe.rand hb hSec hpfx
  · rcases mem_rules hstep.mem with rfl | rfl | rfl
    · -- `NewKey` sends its handle, which is not a key
      simp only [NewKey, List.length_cons, List.length_nil] at ho ho'
      obtain rfl : o = 0 := by omega
      simp only [List.getElem_cons_zero] at ho'
      subst ho'
      (try dsimp only [NewKey.h, NewKey.k]; rw [freshVec_get _ _ 0 (by decide)])
      refine .atom _ (hb.app_rnd _ _) ?_
      rintro ⟨pre', σ', hs', h', he⟩
      have := (hstep.fresh_unique rule_names_nodup h' (i := 0) (j := 1) (by decide) (by decide) he).2.2
      omega
    · -- `EncryptMsg` encrypts under a stored key
      simp only [EncryptMsg, List.length_cons, List.length_nil] at ho ho'
      obtain rfl : o = 0 := by omega
      simp only [List.getElem_cons_zero] at ho'
      subst ho'
      rw [app_node sig_builtin rfl (by decide)]
      have hl : hs.length = 2 := by have := hstep.checks.1; simpa [EncryptMsg] using this
      match hs, hl with
      | [h1, h2], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.persistent (.user (Fact.Store σ.h σ.k)), h1) (by simp [EncryptMsg])
        obtain ⟨pre', σ', hs', h', -, hk'⟩ := store_from hes hst
        exact .senc _ _ ⟨pre', σ', hs', h', hk'⟩ trivial
    · -- `WrapKey` encrypts a stored key under another one
      simp only [WrapKey, List.length_cons, List.length_nil] at ho ho'
      obtain rfl : o = 0 := by omega
      simp only [List.getElem_cons_zero] at ho'
      subst ho'
      rw [app_node sig_builtin rfl (by decide)]
      have hl : hs.length = 3 := by have := hstep.checks.1; simpa [WrapKey] using this
      match hs, hl with
      | [h1, h2, h3], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.persistent (.user (Fact.Store σ.h2 σ.k2)), h2) (by simp [WrapKey])
        obtain ⟨pre', σ', hs', h', -, hk'⟩ := store_from hes hst
        exact .senc _ _ ⟨pre', σ', hs', h', hk'⟩ trivial

end Minimal_Crypto_API.Proofs

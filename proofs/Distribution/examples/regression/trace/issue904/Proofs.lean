/-
  Design document §16 (D70): `secret` of `examples/regression/trace/issue904.spthy` (Tamarin issue
  904: a marker under `fst` and a multiset union), proven with Bob DyLean's methodology, without
  hypotheses.

  `Gen` outputs `fst(<tamXCAfoo(~s), 'c'>) ++ 'c'`, that is `tamXCAfoo(~s) + 'c'`. `tamXCAfoo` has no
  equations, so the attacker learns nothing from an application of it: it is declared a key
  derivation whose protocol label is public (design document §16, D58), so `tamXCAfoo(~s)` is
  publishable while `~s` stays secret.
-/
import Distribution.examples.regression.trace.issue904.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace MarkerSecrecy

#tamarin_proof_traces roles [("tamXCAfoo", Tamarin.Role.kdf)]

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ _ := Label.pub

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

instance factInv : FactInv Fact where
  inv f _ := nomatch f
  inv_later := fun f => nomatch f

/-- `Secret(s)`: `s` is secret. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret s => s.Invariant tr ∧ s.label tr = Label.secret

#tamarin_proof_invariant

#tamarin_proof_kit

theorem kdf_role : AppRoles.role "tamXCAfoo" = some .kdf := rfl

/-- An application of `tamXCAfoo` is publishable. -/
theorem marker_publishable {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) :
    tamXCAfoo(x).Publishable tr := by
  rw [app_free sig_known rfl (by decide)]
  refine ⟨(node_Invariant_kdf kdf_role (by decide) _ _).2 (by simpa using hx), ?_⟩
  rw [node_label_kdf kdf_role (by decide)]
  intro trL _ _
  simp only [Label.isCorrupt_join]
  exact .inl (Label.isCorrupt_pub _)

theorem gen_ok : RuleInv Gen (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  have h0 := hfr 0 (by decide)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Gen, List.mem_singleton] at ha
    subst ha
    exact ⟨h0.1, h0.2.1⟩
  intro tr' hle _ _
  refine ⟨by simp [Gen], ?_⟩
  intro m hm
  simp only [Gen, List.mem_singleton] at hm
  subst hm
  have hs := Bytes.Invariant.mono_fast _ _ _ hle h0.1
  have hc := pub_publishable "c" tr'
  have hfst : fst(⟪tamXCAfoo(fr[0]), pub "c"⟫).Publishable tr' :=
    app_publishable sig_known "fst" _ (by
      simp only [List.mem_singleton, forall_eq]
      exact tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨marker_publishable hs, hc⟩))
  exact app_publishable sig_known "union" _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hfst, hc⟩)⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl
  exact ⟨_, gen_ok⟩

/-- **`secret`**, proven with Bob DyLean's methodology, without hypotheses. -/
theorem secret_proof : secret := by
  intro tr h _ _ s i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨hsi, hsl⟩ : s.Invariant (trP.prefix i) ∧ s.label (trP.prefix i) = Label.secret :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  exact not_K_of_secret hinv hsi hsl hj

end MarkerSecrecy

import Distribution.examples.csf26_ac.multiset_UD.csf19_wrapping.siv.Theory
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.Traces.Origin
import Shared.Lemmas.AcWrappingKeyShared

open DY Tamarin
open Tamarin.Notation

namespace PKCS11_siv.AcKeyProofs

-- The printed rules inline these four let-bindings from the original theory.
private abbrev Encrypt.nctr (σ : Encrypt.Vars) (_ : Vector Bytes Encrypt.nFresh) := add(pub "1",σ.ctr)
private abbrev Wrap.nctr (σ : Wrap.Vars) (_ : Vector Bytes Wrap.nFresh) := add(pub "1",σ.ctr)
private abbrev Derive.l (_ : Derive.Vars) (_ : Vector Bytes Derive.nFresh) := add(pub "1",pub "1")
private abbrev Unwrap.el (σ : Unwrap.Vars) (_ : Vector Bytes Unwrap.nFresh) := fst(getIV(σ.c))

run_cmd AcWrappingKeyShared.reuse .siv "#tamarin_proof_traces" "#tamarin_proof_invariant"

#tamarin_proof_invariant_ac
#tamarin_proof_kit_ac

theorem hsenc (k n a m : Bytes) : senc_u(k, n, a, m) = node "senc_u" [k, n, a, m] :=
  by rw [app_noAC (by rfl)]; exact app_free sig_knownAC.base rfl (by decide)
theorem htrue : true() = node "true" [] := by rw [app_noAC (by rfl)]; exact app_free sig_knownAC.base rfl (by decide)
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_nodeAC sig_knownAC rfl a b
theorem hkdf (a b : Bytes) : kdf(a, b) = node "kdf" [a, b] := by rw [app_noAC (by rfl)]; exact app_free sig_knownAC.base rfl (by decide)
theorem happ_pair (a b : Bytes) : app sig "pair" [a, b] = node "pair" [a, b] :=
  app_reservedAC sig_knownAC rfl (by decide) (by decide)
theorem htuple4 (a b c d : Bytes) : ⟪a, b, c, d⟫ = node "pair" [a, node "pair" [b, node "pair" [c, d]]] := by
  simp only [tuple, happ_pair]

theorem sig_rules : sig.rules = [
    ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "getIV" [.app "senc_u" [.var 0, .var 1, .var 2, .var 3]], .var 1⟩,
    ⟨.app "getTag" [.app "senc_u" [.var 0, .var 1, .var 2, .var 3]], .var 2⟩,
    ⟨.app "sdec_u" [.var 0, .var 1, .var 2, .app "senc_u" [.var 0, .var 1, .var 2, .var 3]], .var 3⟩,
    ⟨.app "sdecSuc" [.var 0, .var 1, .var 2, .app "senc_u" [.var 0, .var 1, .var 2, .var 3]], .app "true" []⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩] := rfl

/-- `f(args)` is a node, or the result of an equation. -/
theorem app_cases (f : String) (args : List Bytes) (h1 : (sig.multiset && decide (f = "union")) = false)
    (h2 : (sig.dh && Semantics.Signature.dhSyms.contains f) = false) (h3 : (sig.xor && decide (f = "xor")) = false)
    (hac : sig.acSym? f = none) :
    app sig f args = node f args ∨ ∃ r ∈ sig.rules, r.rewrite? f args = some (app sig f args) := by
  unfold Tamarin.app
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => exact .inl (by rw [hac]; rfl)
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact .inr ⟨r, hr, hrw⟩

run_cmd AcWrappingKeyShared.reuse .siv "theorem rewrite_sdecSuc" "theorem app_sdecSuc_true"

theorem app_sdecSuc_true {k n a c : Bytes} (h : sdecSuc(k, n, a, c) = node "true" []) :
    ∃ m, c = node "senc_u" [k, n, a, m] := by
  rcases app_cases "sdecSuc" [k, n, a, c] (by decide) (by decide) (by decide) rfl with h' | ⟨r, hr, hrw⟩
  · rw [h'] at h; exact absurd (node_inj h).1 (by decide)
  rw [sig_rules] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (have := rewrite_root rfl hrw; simp at this; done)
  obtain ⟨k', n', a', m, he⟩ := rewrite_sdecSuc hrw
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  exact ⟨m, rfl⟩

run_cmd AcWrappingKeyShared.reuse .siv "theorem app_sdec4" "/-- **`Key_UniqueLevelandHandle`**"

theorem Key_UniqueLevelandHandle_proof : Key_UniqueLevelandHandle := by
  intro tr h _ hres d D k l L hh H i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  have hnv : ∀ x a, ActionAt trP.erase x (LAction.user a) → ¬ Viol a := by
    intro x a hx hv
    cases a with
    | IsTrue y => exact hv (hres.2.2.1 y x hx)
    | Eq y z => exact hv (hres.2.2.2.1 y z x hx)
    | Neq y z => simp only [Viol] at hv; subst hv; exact hres.2.2.2.2.1 y x hx
    | _ => exact hv
  have hnb : ¬ badLabel.IsCorrupt trP.erase := fun ⟨x, a, hx, hv⟩ => hnv x a hx hv
  have hcr : ∀ {i d k h l}, ActionAt trP.erase i (LAction.user (Action.InitKey d k h l)) →
      ∃ x, ActionAt trP.erase x (LAction.user (Action.CreateKey k h l)) := by
    intro i d k h l hi
    obtain ⟨ri, hri, hmem, hI⟩ := act_inv hinv hi
    rcases hI (fun b hb => hnv i b ⟨ri, hri, hb⟩) with hb | hc | ⟨x, hx⟩
    · exact (hnb (badLabel.isCorrupt_mono _ _ (prefix_erase_le trP i) hb)).elim
    · exact ⟨i, ri, hri, hc⟩
    · exact ⟨x, actionAt_later (prefix_erase_le trP i) hx⟩
  obtain ⟨x, hx⟩ := hcr hi
  obtain ⟨y, hy⟩ := hcr hj
  obtain ⟨e1, e2⟩ := create_unique h hx hy
  exact ⟨e2, e1⟩

end PKCS11_siv.AcKeyProofs

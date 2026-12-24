/-
  A conflicting verdict with a user-defined AC symbol without equations
  (`Tests/Regression/VerdictComparisons/TraceProperties/ContraPureAC.spthy`): a multiset `madd/2 [AC]` with the element destructor
  `elem`, as in `examples/csf26-ac/multiset-UD`.

  Tamarin reports `learn_key` as verified (a trace in which the attacker sends the key) and falsifies
  `key_secret`, with and without `--no-ndc`. Its trace is no trace: `Echo` receives `madd(t, y)`, whose
  `KU` goal Tamarin leaves unsolved (an AC term over message variables, PR #883), and `Echo`'s output
  `KD(t)` feeds the premise `KD(~k)` without `t` being instantiated — the xor bug of the first scan,
  without exclusive or. The replay rejects the trace (`lean-error`). Lean proves the opposite verdicts,
  without hypotheses, with Bob DyLean's labels: the key is secret, and `Echo` only returns a summand of
  a sum that the attacker sent, which is publishable (a sum's label is the meet of its elements').
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.ProtocolProofs.ACMultiset
import Regression.VerdictComparisons.TraceProperties.ContraPureAC
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace ContraPureAC

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := True
  hashPred _ _ := True

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-- A key of `Gen`. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage Usage.nothing tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk k => ltk k tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    exact lift3 hle h

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Key k => k.Invariant tr ∧ k.label tr = Label.secret
    | _ => True

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

/-! ## Sums of `madd` -/

theorem s_def : sig.acSym? "madd" = some { name := "madd", elem := some "elem" } := by decide

/-- `madd` builds `mkUnionN` (a user AC symbol without unit). -/
theorem app_madd (a b : Bytes) : app sig "madd" [a, b] = mkUnionN "madd" [a, b] := by
  rw [(app_acSym sig_knownAC s_def [a, b]).2, mkAC_eq rfl]

/-- A normal value is a good sum of `madd` (`normal_ugoodN`). -/
theorem normal_good {b : Bytes} (h : IsNormal sig b) : UGoodN "madd" b :=
  normal_ugoodN (s := { name := "madd", elem := some "elem" }) bytes_disjoint (by decide) (by decide)
    (by decide) (by decide) rfl (by decide)
    (by
      intro n hn
      simp [Semantics.Signature.hasSym, sig, Semantics.Signature.merge, Semantics.Signature.pairing] at hn
      omega)
    (by decide) (by decide) h

theorem unionArgsN_length_pos {b : Bytes} (h : UGoodN "madd" b) : 1 ≤ (unionArgsN "madd" b).length := by
  rcases h.unionArgs_cases with he | ⟨h2, -⟩
  · rw [he]; simp
  · omega

/-- **A summand of a publishable sum is publishable**: `Echo` returns only what the attacker could get. -/
theorem echo_publishable {tr : ProofTrace} {x y : Bytes} (hx : IsNormal sig x) (hy : IsNormal sig y)
    (h : (app sig "madd" [x, y]).Publishable tr) : x.Publishable tr := by
  obtain ⟨-, hres, hrole, hpriv, -⟩ := sig_knownAC.of_mem (List.mem_of_find?_eq_some s_def)
  have gx := normal_good hx
  have gy := normal_good hy
  have hel : ∀ a ∈ unionArgsN "madd" x, a.Publishable tr := by
    intro a ha
    have h' := acArgs_publishable hres hrole hpriv h
    apply h' a
    rw [acArgs_eq rfl, app_madd]
    have hlen : 2 ≤ ([x, y].flatMap (unionArgsN "madd")).length := by
      have := unionArgsN_length_pos gx
      have := unionArgsN_length_pos gy
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
      omega
    unfold mkUnionN
    split
    · next z hz =>
      have := congrArg List.length hz
      rw [List.length_mergeSort, List.length_singleton] at this
      omega
    · rw [unionArgsN_self]
      exact (List.mem_mergeSort).2 (List.mem_flatMap.2 ⟨x, by simp, ha⟩)
  cases gx with
  | atom _ hv => exact hel x (by rw [unionArgsN_of_none hv]; simp)
  | app f args hf _ => exact hel _ (by rw [unionArgsN_node hf]; simp)
  | union args _ _ _ =>
    rw [unionArgsN_self] at hel
    exact node_publishable hel (.inr hpriv)

/-! ## The rules keep the invariant -/

theorem gen_ok : RuleInvF Gen (fun _ _ => (fun _ => Label.secret, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    have h0 := hfr 0 (by decide)
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [Gen]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [Gen, List.mem_singleton] at ha
      subst ha
      exact ⟨h0.1, h0.2.1⟩
    · intro c hc
      simp only [Gen, List.mem_singleton] at hc
      subst hc
      exact lift3 hle h0⟩

theorem echo_ok : RuleInvF Echo (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr hwf _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.In (app sig "madd" [σ.x, σ.y]))) (by simp [Echo])
    simp only [Prem.fact, stateInv_In] at h1
    refine ⟨by simp [eventInv_mkInstance, Echo, ActInv.inv], fun tr' hle _ _ => ⟨by simp [Echo], ?_⟩⟩
    intro o ho
    simp only [Echo, List.mem_singleton] at ho
    subst ho
    exact echo_publishable hwf.1 hwf.2 (Bytes.Publishable.mono_fast _ _ _ hle h1)⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl
  · exact ⟨_, gen_ok⟩
  · exact ⟨_, echo_ok⟩

/-! ## The verdicts -/

/-- A key of `Gen` is never sent by the attacker. -/
theorem key_not_known {trP : ProofTrace} (hinv : trP.Invariant) {k : Bytes} {i j : Nat}
    (hi : ActionAt trP.erase i (LAction.user (Action.Key k)))
    (hj : ActionAt trP.erase j (LAction.K k : LAction Action)) : False := by
  obtain ⟨-, -, -, hki, hkl⟩ := act_inv hinv hi
  obtain ⟨hkd, hc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkd),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
  exact Label.not_isCorrupt_secret _ hc

/-- Tamarin: `learn_key (exists-trace): verified`. -/
theorem learn_key_refutation : ¬ learn_key := by
  rintro ⟨tr, h, -, -, k, i, j, hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact key_not_known hinv hi hj

/-- Tamarin: `key_secret (all-traces): falsified - found trace`. -/
theorem key_secret_proof : key_secret := by
  intro tr h _ _ k i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact key_not_known hinv hi hj

end ContraPureAC

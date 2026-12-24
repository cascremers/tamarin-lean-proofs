/-
  A conflicting verdict with a user-defined AC symbol (`Tests/Regression/VerdictComparisons/TraceProperties/ContraXorUD.spthy`).

  `ContraXor` of the first scan (`Tests/Regression/VerdictComparisons/TraceProperties/`) with the exclusive or declared by the user,
  `xorr/2 [AC]` with unit `zeroo`, as in `examples/csf26-ac`. With its default options Tamarin reports
  both exists-trace lemmas as verified and falsifies `queried_first`, with the same non-trace as for the
  builtin `xor`; with `--no-ndc`, the option of the gatekeeper and the replay for AC symbols (D159), it
  does not terminate, so the pipeline sees no verdict. Lean proves the opposite verdicts of the three
  lemmas, without hypotheses, with the label theory for user AC symbols (`TamarinDyLean/ProtocolProofs/ACLabels.lean`).

  The argument is `ContraXor`'s: a key's label is corrupt once the trace has a `Resp(y, k)` with
  `y ≠ k`; `Resp` logs its event before it sends `xorr(x, k)`, a sum of publishable values (for `x ≠ k`
  because `k`'s label is then corrupt, for `x = k` because the attacker knew `x`); so every output is
  publishable, and a key that the attacker sends was queried with another value before.
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import Regression.VerdictComparisons.TraceProperties.ContraXorUD
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace ContraXorUD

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

/-- The label of a key `v`: corrupt once the trace has a query `Resp(y, v)` with `y ≠ v`. -/
def queried (v : Bytes) : Label where
  IsCorrupt tr := ∃ j y, y ≠ v ∧ ActionAt tr j (LAction.user (Action.Resp y v))
  isCorrupt_mono := fun _ _ hle ⟨j, y, hne, h⟩ => ⟨j, y, hne, actionAt_later hle h⟩

/-- A key of `Gen`. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = queried k ∧ k.HasUsage Usage.nothing tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk k => ltk k tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    exact lift3 hle h

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Key k => ltk k tr
    | _ => True

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

/-- A user exclusive or of publishable values is publishable (`mkAC_publishable`). -/
theorem xorr_publishable {tr : ProofTrace} {a b : Bytes} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (xorr(a, b)).Publishable tr := by
  have hs : sig.acSym? "xorr" = some { name := "xorr", unit := some "zeroo" } := by decide
  rw [(app_acSym sig_knownAC hs [a, b]).2]
  obtain ⟨hunit, hres, hrole, hpriv, -⟩ := sig_knownAC.of_mem (List.mem_of_find?_eq_some hs)
  refine mkAC_publishable hres hrole hpriv hunit ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl)
  · exact ha
  · exact hb

/-! ## The rules keep the invariant -/

theorem gen_ok : RuleInvF Gen (fun _ _ => (queried, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [Gen]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [Gen, List.mem_singleton] at ha
      subst ha
      exact hfr 0 (by decide)
    · intro c hc
      simp only [Gen, List.mem_singleton] at hc
      subst hc
      exact lift3 hle (hfr 0 (by decide))⟩

theorem resp_ok : RuleInvF Resp (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.k))) (by simp [Resp])
    have h2 := hprems (Prem.linear (LFact.In σ.x)) (by simp [Resp])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : ltk σ.k tr := h1
    refine ⟨by simp [eventInv_mkInstance, Resp, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Resp], ?_⟩⟩
    obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    have hx : σ.x.Publishable tr' := Bytes.Publishable.mono_fast _ _ _ hle h2
    have hk : σ.k.Publishable tr' := by
      by_cases hxk : σ.x = σ.k
      · exact hxk ▸ hx
      · obtain ⟨hki, hkl, -⟩ := lift3 hle h1
        refine ⟨hki, ?_⟩
        rw [hkl, ← Label.isCorrupt_eq_canFlow_pub]
        exact ⟨j, σ.x, hxk, hj _ (by simp [Resp])⟩
    intro o ho
    simp only [Resp, List.mem_singleton] at ho
    subst ho
    exact xorr_publishable hx hk⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl
  · exact ⟨_, gen_ok⟩
  · exact ⟨_, resp_ok⟩

/-! ## The verdicts -/

/-- A key that the attacker sends at `j` was queried with another value before `j`. -/
theorem queried_before {trP : ProofTrace} (hinv : trP.Invariant) {k : Bytes} {i j : Nat}
    (hi : ActionAt trP.erase i (LAction.user (Action.Key k)))
    (hj : ActionAt trP.erase j (LAction.K k : LAction Action)) :
    ∃ l y, y ≠ k ∧ l < j ∧ ActionAt trP.erase l (LAction.user (Action.Resp y k)) := by
  obtain ⟨-, -, -, hki, hkl, -⟩ := act_inv hinv hi
  obtain ⟨rk, hrk, hmk⟩ := hj
  have hkp : k.Publishable (trP.prefix j) :=
    Trace.eventInv_of_eventLoggedAt rk j trP hinv hrk _ hmk
  have hc := corrupt_of_canFlow hkp.2
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkp.1),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
  obtain ⟨l, y, hne, hl⟩ := hc
  rw [Trace.erase_prefix] at hl
  obtain ⟨hlt, hl⟩ := actionAt_prefix hl
  exact ⟨l, y, hne, hlt, hl⟩

/-- Tamarin (default options): `learn_without_query (exists-trace): verified`. -/
theorem learn_without_query_refutation : ¬ learn_without_query := by
  rintro ⟨tr, h, -, -, k, i, j, hi, hj, hno⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨l, y, -, -, hl⟩ := queried_before hinv hi hj
  exact hno ⟨y, l, hl⟩

/-- Tamarin (default options): `learn_with_only_self_queries (exists-trace): verified`. -/
theorem learn_with_only_self_queries_refutation : ¬ learn_with_only_self_queries := by
  rintro ⟨tr, h, -, -, k, i, j, hi, hj, hall⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨l, y, hne, -, hl⟩ := queried_before hinv hi hj
  exact hne (hall y l hl)

/-- Tamarin (default options): `queried_first (all-traces): falsified - found trace`. -/
theorem queried_first_proof : queried_first := by
  intro tr h _ _ k i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨l, y, hne, hlt, hl⟩ := queried_before hinv hi hj
  exact ⟨y, l, hl, hlt, hne⟩

end ContraXorUD

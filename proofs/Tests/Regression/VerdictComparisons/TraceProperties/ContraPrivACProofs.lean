/-
  A conflicting verdict with a private user-defined AC symbol (`Tests/Regression/VerdictComparisons/TraceProperties/ContraPrivAC.spthy`).

  Tamarin reports `got` as verified and falsifies `never_got` after simplification alone: it never
  opens the goal `KU(kk(x, y))`, an AC term over message variables (`isTrivialACFunSymTerm` in
  `openGoals`, Tamarin PR #883), although `kk` is private. The replay finds no derivation of
  `kk('?x', '?y')` (`mismatch`). Lean proves the opposite verdicts, without hypotheses: no rule sends
  anything, the attacker cannot apply the private `kk`, so it never knows a value with a `kk` node
  (DyLean's least fixpoint of the attacker's knowledge, unfolded, as for D148); but `Recv` needs
  `In(kk(x, y))`, and for normal `x`, `y` the sum `kk(x, y)` is a `kk` node.
-/
import Regression.VerdictComparisons.TraceProperties.ContraPrivAC
import Distribution.Shared.SAPIC.TraceLemmas
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.ACMultiset
import TamarinDyLean.ProtocolProofs.Secrecy

open DY Tamarin
open Tamarin.Notation

namespace ContraPrivAC

#tamarin_disjointness

/-! ## The signature -/

theorem e_funs : sig.funs = [⟨"pair", 2, false⟩, ⟨"fst", 1, false⟩, ⟨"snd", 1, false⟩, ⟨"kk", 2, true⟩] := by
  with_unfolding_all rfl

theorem e_ac : sig.ac = [{ name := "kk" }] := by with_unfolding_all rfl

theorem e_multiset : sig.multiset = false := by with_unfolding_all rfl
theorem e_dh : sig.dh = false := by with_unfolding_all rfl
theorem e_xor : sig.xor = false := by with_unfolding_all rfl

/-- The equations: `fst(<x, y>) = x` and `snd(<x, y>) = y`. -/
theorem mem_sig_rules {r : Semantics.RRule} (h : r ∈ sig.rules) :
    r = ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩ := by
  have e : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩] := by with_unfolding_all rfl
  rw [e] at h
  simpa using h

/-- The symbols the attacker may apply: the projections and pairs, not the private `kk`. -/
theorem name_of_canApply {f : String} {args : List Bytes} (h : sig.canApply f args = true) :
    f = "pair" ∨ f = "fst" ∨ f = "snd" := by
  have hp := Semantics.Signature.isPublic_of_canApply h
  unfold Semantics.Signature.isPublic at hp
  rw [e_funs] at hp
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true] at hp
  rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- A normal value is a good sum of `kk` (`normal_ugoodN`). -/
theorem normal_good {b : Bytes} (h : IsNormal sig b) : UGoodN "kk" b :=
  normal_ugoodN (s := { name := "kk" }) bytes_disjoint e_multiset e_dh e_xor e_ac rfl (by decide)
    (by
      intro n hn
      unfold Semantics.Signature.hasSym at hn
      rw [e_funs] at hn
      simp at hn
      omega)
    (by decide) (by decide) h

/-! ## Values without `kk` -/

/-- `b` has no application of `kk`, at its root or below. -/
def NoKK (b : Bytes) : Prop := ∀ args, b ≠ node "kk" args ∧ ¬ StrictSubterm (node "kk" args) b

theorem strictSubterm_app {x y : Bytes} (h : StrictSubterm x y) : ∃ v, y.view? AppF = some v := by
  induction h with
  | arg hv _ => exact ⟨_, hv⟩
  | union hv _ _ _ => exact ⟨_, hv⟩
  | trans _ _ _ ih2 => exact ih2

theorem strictSubterm_node {y z : Bytes} (h : StrictSubterm y z) :
    ∀ {f : String} {args : List Bytes}, z.view? AppF = some ⟨f, args⟩ → f ≠ "union" →
      ∃ a ∈ args, y = a ∨ StrictSubterm y a := by
  induction h with
  | arg hv hx =>
    intro f args hz _
    rw [hv] at hz
    simp only [Option.some.injEq, AppF.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨_, hx, .inl rfl⟩
  | union hv _ _ _ =>
    intro f args hz hf
    rw [hv] at hz
    simp only [Option.some.injEq, AppF.mk.injEq] at hz
    exact (hf hz.1.symm).elim
  | trans h1 _ _ ih2 =>
    intro f args hz hf
    obtain ⟨a, ha, h | h⟩ := ih2 hz hf
    · subst h; exact ⟨_, ha, .inr h1⟩
    · exact ⟨a, ha, .inr (.trans h1 h)⟩

theorem noKK_atom {b : Bytes} (hb : b.view? AppF = none) : NoKK b := by
  intro args
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, node_view] at hb; cases hb
  · obtain ⟨v, hv⟩ := strictSubterm_app h
    rw [hb] at hv; cases hv

theorem noKK_node {f : String} {args : List Bytes} (hf : f ≠ "kk") (hu : f ≠ "union")
    (h : ∀ a ∈ args, NoKK a) : NoKK (node f args) := by
  intro args'
  refine ⟨fun he => hf (node_inj he).1, fun hs => ?_⟩
  obtain ⟨a, ha, he | hs'⟩ := strictSubterm_node hs (node_view f args) hu
  · exact (h a ha args').1 he.symm
  · exact (h a ha args').2 hs'

theorem noKK_arg {f : String} {args : List Bytes} (h : NoKK (node f args)) {a : Bytes} (ha : a ∈ args) :
    NoKK a := by
  intro args'
  have hs : StrictSubterm a (node f args) := .arg (node_view f args) ha
  refine ⟨fun he => (h args').2 (he ▸ hs), fun hs' => (h args').2 (.trans hs' hs)⟩

/-- **An application by the attacker has no `kk`** if its arguments have none: pairs build nodes,
    projections give a component of a pair, and `kk` cannot be applied. -/
theorem noKK_app {f : String} {args : List Bytes} (hc : sig.canApply f args = true)
    (h : ∀ a ∈ args, NoKK a) : NoKK (Tamarin.app sig f args) := by
  have hn := name_of_canApply hc
  have hf : f ≠ "kk" := by rcases hn with rfl | rfl | rfl <;> decide
  have hu : f ≠ "union" := by rcases hn with rfl | rfl | rfl <;> decide
  unfold Tamarin.app
  simp only [e_multiset, e_dh, e_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none =>
    have ha : sig.acSym? f = none := by
      unfold Semantics.Signature.acSym?
      rw [e_ac]
      simp only [List.find?_cons, List.find?_nil]
      split
      · next h' => exact absurd (by simpa using h') (Ne.symm hf)
      · rfl
    simp only [ha]
    exact noKK_node hf hu h
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases mem_sig_rules hr with rfl | rfl
    · obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inl rfl) hrw
      have hp := h _ (List.mem_singleton.2 rfl)
      rcases hb with rfl | rfl
      · exact noKK_arg hp (by simp)
      · exact noKK_arg hp (by simp)
    · obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inr rfl) hrw
      have hp := h _ (List.mem_singleton.2 rfl)
      rcases hb with rfl | rfl
      · exact noKK_arg hp (by simp)
      · exact noKK_arg hp (by simp)

/-- DyLean's attacker rules, as the theory combines them (`#combine`, unfolded). -/
theorem whole_cases {p : Bytes → Prop} {b : Bytes} (h : Bytes.AttackerKnows.Def.whole.Pred p b) :
    (∃ l, b = Literal.literalToBytes l) ∨ (Tamarin.App.attackerKnows sig).Pred p b := by
  unfold Bytes.AttackerKnows.Def.whole instDef_regression_1 attackerKnows at h
  unfold Bytes.AttackerKnows.combine DY.Fixpoint.combine at h
  obtain ⟨id, h⟩ := h
  match id with
  | 0 =>
    unfold attackerKnows.internal Literal.attackerKnows Bytes.AttackerKnows.merge DY.Fixpoint.combine at h
    obtain ⟨j, h⟩ := h
    match j with
    | 0 =>
      unfold Literal.attackerKnows.internal Literal.literalToBytes.attackerKnows at h
      exact .inl h
  | 1 =>
    unfold attackerKnows.internal Random.attackerKnows at h
    exact h.elim
  | 2 =>
    unfold attackerKnows.internal App.attackerKnows at h
    exact .inr h

/-- DyLean's base knowledge, as the theory combines it (`#combine`, unfolded): a message on the network. -/
theorem base_cases {tr : ExecTrace} {b : Bytes} (h : tr.BaseAttackerKnows b) :
    ∃ i, (Trace.at? tr i : Option Network.TracePart.Exec) = some { msg := b } := by
  obtain ⟨i, hi, h⟩ := h
  unfold Trace.BaseAttackerKnows.Def.whole instDef_regression_3 TracePart.baseAttackerKnows at h
  refine ⟨i, ?_⟩
  unfold Trace.at?
  simp only [hi, ↓reduceDIte]
  revert h
  generalize Trace.at tr i hi = e
  rcases e with ⟨id, entry⟩
  intro h
  match id with
  | 0 =>
    simp only [Trace.BaseAttackerKnows.combine, TracePart.baseAttackerKnows.internal,
      Network.TracePart.baseAttackerKnows] at h
    subst h
    with_unfolding_all rfl
  | 1 => simp only [Trace.BaseAttackerKnows.combine, TracePart.baseAttackerKnows.internal,
      Random.TracePart.baseAttackerKnows] at h
  | 2 => simp only [Trace.BaseAttackerKnows.combine, TracePart.baseAttackerKnows.internal,
      PersistentGlobalState.State.TracePart.baseAttackerKnows] at h
  | 3 => simp only [Trace.BaseAttackerKnows.combine, TracePart.baseAttackerKnows.internal,
      ProtocolEvent.TracePart.baseAttackerKnows] at h

/-- **The attacker knows no value with `kk`**: the network holds only its fresh values (the rule has
    no outputs), and its rules keep `NoKK`. -/
theorem knows_noKK {pre : List (Entry Fact Action)} (hpre : ReachableE rules pre) {b : Bytes}
    (hk : b.AttackerKnows (build pre)) : NoKK b := by
  refine Bytes.AttackerKnows.induction NoKK b (build pre) (fun x hx => ?_) (fun x hx => ?_) hk
  · rcases whole_cases hx with ⟨l, rfl⟩ | happ
    · exact noKK_atom (bytes_disjoint.app_lit l)
    · rcases happ with ⟨f, args, hc, rfl, hargs⟩ | ⟨hms, -⟩ | ⟨s, hs, hel, -⟩
      · exact noKK_app hc hargs
      · rw [e_multiset] at hms; cases hms
      · rw [e_ac] at hs
        simp only [List.mem_singleton] at hs
        subst hs
        cases hel
  · obtain ⟨i, hi⟩ := base_cases hx
    rw [at?_build_net trace_disjoint] at hi
    cases hn : pre[i]? with
    | none => rw [hn] at hi; cases hi
    | some e =>
      rw [hn] at hi
      cases e <;> simp only [Option.bind_some, Entry.net?, Option.map_some, Option.map_none, Option.some.injEq,
        reduceCtorEq] at hi
      rename_i m
      have hm : m = x := congrArg Network.TracePart.Exec.msg hi
      subst hm
      rcases net_origin hpre hn with ⟨pre', s, -, -, rfl⟩ | ⟨pre', r, σ, hs, o, ho, hst, -, -⟩
      · exact noKK_atom (bytes_disjoint.app_rnd _ _)
      · exfalso
        rcases mem_rules hst.mem with rfl
        simp [Recv] at ho

/-- The sum `kk(x, y)` of normal values is a `kk` node. -/
theorem kk_node {x y : Bytes} (hx : IsNormal sig x) (hy : IsNormal sig y) : ¬ NoKK (kk(x, y)) := by
  intro h
  have gx := normal_good hx
  have gy := normal_good hy
  have e : Tamarin.app sig "kk" [x, y] = mkUnionN "kk" [x, y] :=
    app_acN (s := { name := "kk" }) e_multiset e_dh e_xor e_ac rfl (by decide) [x, y]
  have hlen : 2 ≤ ([x, y].flatMap (unionArgsN "kk")).length := by
    have l1 : 1 ≤ (unionArgsN "kk" x).length := by
      rcases gx.unionArgs_cases with he | ⟨h2, -⟩
      · rw [he]; simp
      · omega
    have l2 : 1 ≤ (unionArgsN "kk" y).length := by
      rcases gy.unionArgs_cases with he | ⟨h2, -⟩
      · rw [he]; simp
      · omega
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    omega
  change NoKK (Tamarin.app sig "kk" [x, y]) at h
  rw [e] at h
  unfold mkUnionN at h
  split at h
  · next z hz =>
    have := congrArg List.length hz
    rw [List.length_mergeSort, List.length_singleton] at this
    omega
  · exact (h _).1 rfl

/-! ## The verdicts -/

/-- Tamarin: `got (exists-trace): verified`. -/
theorem got_refutation : ¬ got := by
  rintro ⟨tr, hreach, -, -, x, i, hi⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hreach
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, -, -, -⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl
  have hlen := hstep.checks.1
  have hp := hstep.prem
  match hs, hlen with
  | [h0, h1, h2], _ =>
    obtain ⟨-, hst⟩ := hp (Prem.linear (LFact.In (kk(σ.x, σ.y))), h2) (by simp [Recv])
    obtain ⟨pre', -, -, hk, hpre'⟩ := in_origin hes hst
    exact kk_node hstep.wf.1 hstep.wf.2 (knows_noKK hpre' hk)

/-- Tamarin: `never_got (all-traces): falsified - found trace`. -/
theorem never_got_proof : never_got := by
  intro tr h hl hr x i hi
  exact got_refutation ⟨tr, h, hl, hr, x, i, hi⟩

end ContraPrivAC

/-
  Beyond Tamarin (improvement item 20, D269): the three lemmas of
  `examples/regression/trace/soundness-subterm-witness.spthy` that Tamarin cannot decide: its
  search stops with "analysis cannot be finished" (`results/replay.tsv` status `incomplete`), as
  the theory's comment demands ("the residual n << x constraint does not justify a witness; both
  searches must remain incomplete, not claim a trace"). Proven here without hypotheses (D70);
  listed in the historical `beyond.tsv` inventory (coverage counts the lemmas that Tamarin decides, D80).

  The secret `n` of `Gen` is never sent, so the attacker never knows a message that contains it
  (`NoN n`: neither `n` nor a message with `n` strictly below). By DyLean's least fixpoint of the
  attacker's knowledge (as `knows_noAbs` of `MiscSubtermWitnessPublicProofs`):
  * its rules keep `NoN n`: literals are atoms other than `n`, a pair or a hash of such messages has
    no `n` below, and `fst`, `snd` give a component of a pair;
  * the messages on the network are the attacker's own random values, which differ from the step's
    fresh `n` (`StepAt.fresh_ne_rand`), and the hashes `h(~m)` of `PublishHash`, whose fresh `~m`
    differs from `n` (`StepAt.fresh_ne`, different rules).
  A received `x` was sent by the attacker (`in_origin`), so `n` is no strict subterm of `x`
  (`hidden_subterm`), no trace has one (`¬ hidden_subterm_exists`), and `n << h(x)` would need
  `n = x` or `n << x` (`¬ hidden_nested_subterm`).
-/
import Distribution.examples.regression.trace.soundness_subterm_witness.Theory
import Distribution.examples.regression.trace.soundness_subterm_witness.RegSoundnessSubtermWitnessProofs
import Distribution.Shared.SAPIC.TraceLemmas
import TamarinDyLean.ProtocolProofs.Secrecy

open DY Tamarin
open Tamarin.Notation

namespace SoundnessSubtermWitness

/-! ## The attacker's knowledge (as in `MiscSubtermWitnessPublicProofs`) -/

theorem sig_rules_eq : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩] := by with_unfolding_all rfl

/-- DyLean's attacker rules, as the theory combines them (`#combine`, unfolded). -/
theorem whole_cases {p : Bytes → Prop} {b : Bytes} (h : Bytes.AttackerKnows.Def.whole.Pred p b) :
    (∃ l, b = Literal.literalToBytes l) ∨ (Tamarin.App.attackerKnows sig).Pred p b := by
  unfold Bytes.AttackerKnows.Def.whole instDef_distribution_1 attackerKnows at h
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

/-- DyLean's base knowledge, as the theory combines it: a message on the network. -/
theorem base_cases {tr : ExecTrace} {b : Bytes} (h : tr.BaseAttackerKnows b) :
    ∃ i, (Trace.at? tr i : Option Network.TracePart.Exec) = some { msg := b } := by
  obtain ⟨i, hi, h⟩ := h
  unfold Trace.BaseAttackerKnows.Def.whole instDef_distribution_3 TracePart.baseAttackerKnows at h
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

/-- The strict subterms of a node other than a union: its arguments and their strict subterms. -/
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

/-! ## `NoN n`: a message without `n` -/

/-- Neither `n` nor a message with `n` strictly below. -/
def NoN (n b : Bytes) : Prop := b ≠ n ∧ ¬ StrictSubterm n b

theorem non_atom {n b : Bytes} (hb : b.view? AppF = none) (hne : b ≠ n) : NoN n b :=
  ⟨hne, fun h => by obtain ⟨v, hv⟩ := strictSubterm_app h; rw [hb] at hv; cases hv⟩

theorem non_node {n : Bytes} (hn : n.view? AppF = none) {f : String} {args : List Bytes} (hu : f ≠ "union")
    (h : ∀ a ∈ args, NoN n a) : NoN n (node f args) := by
  refine ⟨fun he => ?_, fun hs => ?_⟩
  · rw [← he, node_view] at hn; cases hn
  · obtain ⟨a, ha, he | hs'⟩ := strictSubterm_node hs (node_view f args) hu
    · exact (h a ha).1 he.symm
    · exact (h a ha).2 hs'

theorem non_arg {n : Bytes} {f : String} {args : List Bytes} (h : NoN n (node f args)) {a : Bytes}
    (ha : a ∈ args) : NoN n a := by
  have hs : StrictSubterm a (node f args) := .arg (node_view f args) ha
  exact ⟨fun he => h.2 (he ▸ hs), fun hs' => h.2 (.trans hs' hs)⟩

/-- The symbols the attacker may apply are the signature's: `pair`, `fst`, `snd`, `h`. -/
theorem ne_union_of_canApply {f : String} {args : List Bytes} (h : sig.canApply f args = true) :
    f ≠ "union" := by
  have hp := Semantics.Signature.isPublic_of_canApply h
  have e : sig.funs = [⟨"pair", 2, false⟩, ⟨"fst", 1, false⟩, ⟨"snd", 1, false⟩, ⟨"h", 1, false⟩] := by
    with_unfolding_all rfl
  rintro rfl
  simp [Semantics.Signature.isPublic, e] at hp

/-- **An application by the attacker keeps `NoN n`.** -/
theorem non_app {n : Bytes} (hn : n.view? AppF = none) {f : String} {args : List Bytes}
    (hc : sig.canApply f args = true) (h : ∀ a ∈ args, NoN n a) : NoN n (Tamarin.app sig f args) := by
  unfold Tamarin.app
  simp only [sig_multiset, sig_dh, sig_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none =>
    have : sig.acSym? f = none := by simp [Semantics.Signature.acSym?, sig_ac]
    rw [this]
    exact non_node hn (ne_union_of_canApply hc) h
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rw [sig_rules_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inl rfl) hrw
      have hp := h _ (List.mem_singleton.2 rfl)
      rcases hb with rfl | rfl
      · exact non_arg hp (by simp)
      · exact non_arg hp (by simp)
    · obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inr rfl) hrw
      have hp := h _ (List.mem_singleton.2 rfl)
      rcases hb with rfl | rfl
      · exact non_arg hp (by simp)
      · exact non_arg hp (by simp)

/-- A literal is no fresh value. -/
theorem lit_ne_fresh (l : ByteArray) (t s : Nat) : (Literal.literalToBytes l : Bytes) ≠ freshValue t s := fun he => by
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) he
  simp [Literal.bytesToLiteral_literalToBytes, bytes_disjoint.lit_rnd] at this

/-- **The attacker knows no message with the fresh value `n`** if none is on the network. -/
theorem knows_non {k : Nat} {pre : List (Entry Fact Action)}
    (hnet : ∀ (i : Nat) (m : Bytes), pre[i]? = some (Entry.net m : Entry Fact Action) → NoN (freshValue k 32) m) {b : Bytes}
    (hk : b.AttackerKnows (build pre)) : NoN (freshValue k 32) b := by
  have hn : (freshValue k 32).view? AppF = none := bytes_disjoint.app_rnd _ _
  refine Bytes.AttackerKnows.induction (NoN (freshValue k 32)) b (build pre) (fun x hx => ?_)
    (fun x hx => ?_) hk
  · rcases whole_cases hx with ⟨l, rfl⟩ | happ
    · exact non_atom (bytes_disjoint.app_lit l) (lit_ne_fresh l k 32)
    · rcases happ with ⟨f, args, hc, rfl, hargs⟩ | ⟨hms, -⟩ | ⟨s, hs, -⟩
      · exact non_app hn hc hargs
      · rw [sig_multiset] at hms; cases hms
      · simp [sig_ac] at hs
  · obtain ⟨i, hi⟩ := base_cases hx
    rw [at?_build_net trace_disjoint] at hi
    cases hp : pre[i]? with
    | none => rw [hp] at hi; cases hi
    | some e =>
      rw [hp] at hi
      cases e <;> simp only [Option.bind_some, Entry.net?, Option.map_some, Option.map_none, Option.some.injEq,
        reduceCtorEq] at hi
      rename_i m
      have hm : m = x := congrArg Network.TracePart.Exec.msg hi
      subst hm
      exact hnet i m hp

/-- The fresh value of a step of `Gen` is not on the network of any prefix of the trace. -/
theorem net_non {es : List (Entry Fact Action)} {preG : List (Entry Fact Action)} {σG : Gen.Vars}
    {hsG : List Nat} (hG : StepAt rules es preG Gen σG hsG) {pre : List (Entry Fact Action)}
    (hpre : ReachableE rules pre) (hpfx : pre <+: es) :
    ∀ (i : Nat) (m : Bytes), pre[i]? = some (Entry.net m : Entry Fact Action) → NoN (freshValue (preG.length + 0) 32) m := by
  have hn : (freshValue (preG.length + 0) 32).view? AppF = none := bytes_disjoint.app_rnd _ _
  intro i m hm
  rcases net_origin hpre hm with ⟨pre', s, hp', -, rfl⟩ | ⟨pre', r, σ, hs, o, ho, hst, hout, -⟩
  · refine non_atom (bytes_disjoint.app_rnd _ _) (fun he => ?_)
    exact hG.fresh_ne_rand (by decide) (hp'.trans hpfx) he.symm
  · have hst' : StepAt rules es pre' r σ hs := ⟨hst.mem, hst.wf, hst.reach, hst.checks, hst.pfx.trans hpfx⟩
    rcases mem_rules hst.mem with rfl | rfl | rfl
    · simp [Gen] at ho
    · simp [Recv] at ho
    · simp only [PublishHash, List.length_singleton, Nat.lt_one_iff] at ho
      subst ho
      simp only [PublishHash, List.getElem_singleton] at hout
      subst hout
      have hne := hG.fresh_ne (by with_unfolding_all decide) hst' (i := 0) (j := 0) (by decide) (by decide)
        (by decide)
      rw [eh]
      refine non_node hn (by decide) (fun a ha => ?_)
      simp only [List.mem_singleton] at ha
      subst ha
      refine non_atom ?_ (fun he => hne ?_)
      · simp only [PublishHash.n, freshVec_get]
        exact bytes_disjoint.app_rnd _ _
      · rw [← he]; simp [PublishHash.n, freshVec_get]

/-- **The secret of `Gen` is no subterm of a received message.** -/
theorem secret_hidden {tr : ExecTrace} (hreach : tr.Reachable transition) {n x : Bytes} {i j : Nat}
    (hi : ActionAt tr i (LAction.user (Action.Secret n))) (hj : ActionAt tr j (LAction.user (Action.Recv x))) :
    NoN n x := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hreach
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨preG, rG, σG, hsG, hG, -, -, hactG⟩ := user_action_origin hes hri hmem
  obtain ⟨rj, hrj, hmemj⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, -, -, hact⟩ := user_action_origin hes hrj hmemj
  rcases mem_rules hG.mem with rfl | rfl | rfl <;>
    simp only [Gen, Recv, PublishHash, List.mem_singleton, reduceCtorEq, Action.Secret.injEq] at hactG
  rcases mem_rules hstep.mem with rfl | rfl | rfl <;>
    simp only [Gen, Recv, PublishHash, List.mem_singleton, reduceCtorEq, Action.Recv.injEq] at hact
  obtain ⟨u, -, hu, -⟩ := Tamarin.SapicR.prem0_linear hstep rfl
  obtain ⟨pre', hpfx, -, hk, hpre'⟩ := in_origin hes hu
  have hpfx' : pre' <+: es := (List.prefix_append pre' _).trans hpfx
  have hn : n = freshValue (preG.length + 0) 32 := by rw [hactG]; simp [Gen.n, freshVec_get]
  subst hn
  rw [hact]
  exact knows_non (net_non hG hpre' hpfx') hk

/-! ## The lemmas -/

/-- **`hidden_subterm`**: the secret of `Gen` is no strict subterm of a received message. -/
theorem hidden_subterm_proof : hidden_subterm := by
  intro tr hreach _ _ n x i j ⟨hi, hj⟩
  exact (secret_hidden hreach hi hj).2

/-- **`hidden_subterm_exists`** is false (`hidden_subterm`). -/
theorem hidden_subterm_exists_proof : ¬ hidden_subterm_exists := by
  rintro ⟨tr, hreach, -, -, n, x, i, j, hi, hj, hs⟩
  exact (secret_hidden hreach hi hj).2 hs

/-- **`hidden_nested_subterm`** is false: `n << h(x)` needs `n = x` or `n << x`. -/
theorem hidden_nested_subterm_proof : ¬ hidden_nested_subterm := by
  rintro ⟨tr, hreach, -, -, n, x, i, j, hi, hj, hs⟩
  have h := secret_hidden hreach hi hj
  rw [eh] at hs
  obtain ⟨a, ha, he | hs'⟩ := strictSubterm_node hs (node_view "h" [x]) (by decide)
  · simp only [List.mem_singleton] at ha
    subst ha
    exact h.1 he.symm
  · simp only [List.mem_singleton] at ha
    subst ha
    exact h.2 hs'

end SoundnessSubtermWitness

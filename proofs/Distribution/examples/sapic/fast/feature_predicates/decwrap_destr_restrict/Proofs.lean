/-
  Design document §14 item 31, §16 (D70, D152, D208): `cannot_obtain_key` of
  `examples/sapic/fast/feature-predicates/decwrap-destr-restrict.spthy`, on Tamarin's translation of
  the processes, proven with Bob DyLean's methodology, without hypotheses. (The theory is named
  `DecWrapDestr`, as the other `decwrap-destr` theories, so Lake builds it separately.)

  The theory is `basic/running-example.spthy` with a lock around the attacker's `insert <'att', h>,
  'wrap'`, and the check `if IsTrue(encSucc(c, k))` (the user equation
  `encSucc(senc(x, y), y) = true`) in the decryption process. The proof is that of
  `Distribution/examples/sapic/fast/feature_predicates/decwrap_destr_restrict_variant/Proofs.lean` (see there, and `SapicSRunningExampleProofs.lean`),
  with the restriction of that `if` in `P`: `encSucc(c, k) = true` holds only for `c = senc_u(m, k)`.

  The user equation over `senc` renames it `senc_u` (D72), so the builtin's
  `sdec(senc_u(x, y), y) = x` has a builtin's destructor over a user constructor, which `KnownEqs`
  rejects. `TamarinDyLean/ProtocolProofs/RenamedDest.lean` (D208) handles it: `senc_u` has the role that the equation
  gives it, `xenc` (D96), whose predicate `xencPred` plays the part of the encryption predicate, and
  the proof setup is `#tamarin_proof_invariant_dest` and `#tamarin_proof_kit_dest`.
-/
import Distribution.examples.sapic.fast.feature_predicates.decwrap_destr_restrict.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import TamarinDyLean.ProtocolProofs.RenamedDest
import TamarinDyLean.ProtocolProofs.Restricted

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace DecWrapDestr

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the encryption predicate -/

/-- **The label of a handle `h`**: corrupt once `Insert(<'att', h>, 'dec')` is logged. -/
def handleLab (h : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Insert ⟪pub "att", h⟫ (pub "dec")))
  isCorrupt_mono _ _ hle := fun ⟨i, hi⟩ => ⟨i, actionAt_later hle hi⟩

/-- The usage of the key created with the handle `h`. -/
def keyUsage (h : Bytes) : Usage := { type := "DecWrapKey", tag := "", data := some h }

theorem keyUsage_inj {a b : Bytes} (h : keyUsage a = keyUsage b) : a = b := by
  simp only [keyUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- A lookup `IsIn(<'att', h>, 'wrap')` is logged. -/
def Wrapped (h : Bytes) (tr : ExecTrace) : Prop :=
  ∃ i, ActionAt tr i (LAction.user (Action.IsIn ⟪pub "att", h⟫ (pub "wrap")))

theorem Wrapped.later {h : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (hw : Wrapped h tr1) : Wrapped h tr2 :=
  let ⟨i, hi⟩ := hw; ⟨i, actionAt_later hle hi⟩

/-- An honest encryption `senc_u(m, k)` under the key of `h` was made after a lookup of `h`'s
    attribute `wrap`. -/
instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  xencPred _ _ k tr := ∀ h, Bytes.usage k tr = keyUsage h → Wrapped h tr.erase

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  xencPred_later := by
    intro _ _ _ c a k tr1 tr2 _ hwk hle h h' hk
    rw [← Bytes.usage.mono k tr1 tr2 hle hwk] at hk
    exact (h h' hk).later (Trace.erase.mono _ _ hle)
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A handle of the device. -/
def hOk (h : Bytes) (tr : ProofTrace) : Prop := h.Invariant tr ∧ h.label tr = handleLab h

/-- The key created with the handle `h`: secret, with the usage `keyUsage h`. -/
def kOk (h k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage (keyUsage h) tr

/-- No lookup `IsIn(<'att', h>, 'wrap')` is logged in `te`. -/
def NoWrap (h : Bytes) (te : ExecTrace) : Prop := ¬ Wrapped h te

/-- The decryption process: `c` was publishable at a trace `tr0` without a lookup of `h`'s attribute
    `wrap` (if `a` is `dec`). -/
def decOkIf (a c h : Bytes) (tr : ProofTrace) : Prop :=
  ∃ tr0 : ProofTrace, tr0 ≤ tr ∧ c.Publishable tr0 ∧ (a = pub "dec" → NoWrap h tr0.erase)

def decOk (c h : Bytes) (tr : ProofTrace) : Prop :=
  ∃ tr0 : ProofTrace, tr0 ≤ tr ∧ c.Publishable tr0 ∧ NoWrap h tr0.erase

theorem inv_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Invariant tr1) : x.Invariant tr2 :=
  Bytes.Invariant.mono_fast _ _ _ hle h

theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 :=
  Bytes.Publishable.mono_fast _ _ _ hle h

theorem hOk_later {h : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hh : hOk h tr1) : hOk h tr2 :=
  ⟨inv_later hle hh.1, by rw [← Bytes.label.mono h tr1 tr2 hle (Bytes.wellFormed_of_invariant h tr1 hh.1)]; exact hh.2⟩

theorem kOk_later {h k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hk : kOk h k tr1) : kOk h k tr2 :=
  lift3 hle hk

theorem decOkIf_later {a c h : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hd : decOkIf a c h tr1) :
    decOkIf a c h tr2 :=
  let ⟨tr0, h0, h1, h2⟩ := hd; ⟨tr0, Trace.le_trans _ _ _ h0 hle, h1, h2⟩

theorem decOk_later {c h : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hd : decOk c h tr1) : decOk c h tr2 :=
  let ⟨tr0, h0, h1, h2⟩ := hd; ⟨tr0, Trace.le_trans _ _ _ h0 hle, h1, h2⟩

/-- The decryption process after the check: `c` encrypts some `m` under `k`. -/
def sencOk (c k : Bytes) : Prop := ∃ m, node "senc_u" [m, k] = c

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_11111 h => hOk h tr
    | .State_111111 h k | .State_1111111 h k | .State_11111111 h k => hOk h tr ∧ kOk h k tr
    | .State_111111111 h k => hOk h tr ∧ kOk h k tr ∧ (handleLab h).IsCorrupt tr.erase
    | .State_11121 h | .State_111211 _ h => h.Publishable tr
    | .State_1121 c _ => c.Publishable tr
    | .State_11211 a c h => decOkIf a c h tr
    | .State_112111 _ c h => decOk c h tr
    | .State_1121111 _ c k h => decOk c h tr ∧ kOk h k tr
    | .State_11211111 _ c k h | .State_112111111 _ c k h => decOk c h tr ∧ kOk h k tr ∧ sencOk c k
    | .State_1211 a h1 _ => ∃ i, ActionAt tr.erase i (LAction.user (Action.IsIn ⟪pub "att", h1⟫ a))
    | .State_12111 _ h1 _ => Wrapped h1 tr.erase
    | .State_121111 _ h1 _ k1 => Wrapped h1 tr.erase ∧ kOk h1 k1 tr
    | .State_1211111 _ h1 h2 k1 k2 | .State_12111111 _ h1 h2 k1 k2 =>
        Wrapped h1 tr.erase ∧ kOk h1 k1 tr ∧ kOk h2 k2 tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have hle' := Trace.erase.mono _ _ hle
    cases f
    all_goals first
      | trivial
      | exact hOk_later hle h
      | exact ⟨hOk_later hle h.1, kOk_later hle h.2⟩
      | exact ⟨hOk_later hle h.1, kOk_later hle h.2.1, (handleLab _).isCorrupt_mono _ _ hle' h.2.2⟩
      | exact pub_later hle h
      | exact decOkIf_later hle h
      | exact decOk_later hle h
      | exact ⟨decOk_later hle h.1, kOk_later hle h.2⟩
      | exact ⟨decOk_later hle h.1, kOk_later hle h.2.1, h.2.2⟩
      | exact (let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle' hi⟩)
      | exact h.later hle'
      | exact ⟨h.1.later hle', kOk_later hle h.2⟩
      | exact ⟨h.1.later hle', kOk_later hle h.2.1, kOk_later hle h.2.2⟩

/-- What an `Insert(x, v)` says: the key `v` of a handle `h` (`x = <'key', h>`); a handle `h` of the
    device (`x = <'att', h>`, `v = 'dec'`); a handle that the attacker knows (`v = 'wrap'`). -/
def insOk (x v : Bytes) (tr : ProofTrace) : Prop :=
  (∀ h, x = ⟪pub "key", h⟫ → kOk h v tr) ∧ (∀ h, x = ⟪pub "att", h⟫ → v = pub "dec" → hOk h tr) ∧
    (∀ h, x = ⟪pub "att", h⟫ → v = pub "wrap" → h.Publishable tr)

/-- `NewKey(h, k)`: `k` is the key of `h`. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .NewKey h k => kOk h k tr
    | .Insert x v => insOk x v tr
    | _ => True

#tamarin_proof_invariant_dest

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_dest

-- origin and uniqueness lemmas, and the stored premises of rule steps (D82)
#sapic_origin_kit

/-! ## Messages -/

theorem hsenc (m k : Bytes) : senc_u(m, k) = node "senc_u" [m, k] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem htrue : true() = node "true" [] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_free _

theorem pair_inj {a b c d : Bytes} : ⟪a, b⟫ = ⟪c, d⟫ ↔ a = c ∧ b = d := by
  constructor
  · intro h
    rw [hpair, hpair] at h
    have := (node_inj h).2
    simp only [List.cons.injEq, and_true] at this
    exact this
  · rintro ⟨rfl, rfl⟩; rfl

theorem sig_rules : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "encSucc" [.app "senc_u" [.var 0, .var 1], .var 1], .app "true" []⟩,
    ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "sdec" [.app "senc_u" [.var 0, .var 1], .var 1], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩] := rfl

theorem app_sdec (m k : Bytes) : sdec(node "senc_u" [m, k], k) = m := by
  unfold Tamarin.app
  simp [sig_rules, Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, instEquationTerm, List.lookup, Semantics.Signature.dhSyms]

/-- `f(args)` is a node, or the result of an equation. -/
theorem app_cases (f : String) (args : List Bytes)
    (hms : (sig.multiset && f == "union" || sig.dh && Semantics.Signature.dhSyms.contains f) = false) :
    app sig f args = node f args ∨ ∃ r ∈ sig.rules, r.rewrite? f args = some (app sig f args) := by
  obtain ⟨hms, hdh⟩ := Bool.or_eq_false_iff.1 hms
  unfold Tamarin.app
  simp only [not_union hms, hdh, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => exact .inl rfl
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact .inr ⟨r, hr, hrw⟩

/-- **`encSucc(c, k) = true`**: `c` is an encryption under `k`. -/
theorem app_encSucc_true {c k : Bytes} (h : encSucc(c, k) = node "true" []) : ∃ m, c = node "senc_u" [m, k] := by
  rcases app_cases "encSucc" [c, k] rfl with h' | ⟨r, hr, hrw⟩
  · rw [h'] at h; exact absurd (node_inj h).1 (by decide)
  rw [sig_rules] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (have := rewrite_root rfl hrw; simp at this; done)
  obtain ⟨-, s, hs, -⟩ := rewrite_sound hrw
  simp only [instEquationTerms, instEquationTerm, List.cons.injEq, and_true] at hs
  obtain ⟨rfl, rfl⟩ := hs
  exact ⟨_, rfl⟩

theorem senc_role : AppRoles.role "senc_u" = some .xenc := rfl

theorem senc_shape (m k : Bytes) : shape "senc_u" [m, k] = .xenc "senc_u" m k := by
  rw [shape_role senc_role (by decide)]; rfl

/-- An encryption `senc_u(m, k)` with labels of `m` and `k` that flow to each other and the
    predicate `xencPred`, or of a publishable `m` and `k`, is publishable. -/
theorem senc_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Invariant tr) (hk : k.Invariant tr)
    (h : ((m.label tr).CanFlow (k.label tr) tr.erase ∧ (k.label tr).CanFlow (m.label tr) tr.erase ∧
      AppPreds.xencPred "senc_u" m k tr) ∨ (m.Publishable tr ∧ k.Publishable tr)) :
    (node "senc_u" [m, k]).Publishable tr := by
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hm, hk], ?_⟩, ?_⟩
  · rw [senc_shape]; exact h
  · rw [node_label]
    unfold labelRule
    split
    · exact absurd ‹_› (by decide)
    · rw [senc_shape]; exact Label.canFlow_refl _ _

/-- **A publishable `senc_u(m, k)`**: of an honest encryption (`xencPred`), or of a publishable `m`
    and `k`. -/
theorem senc_inv' {m k : Bytes} {tr : ProofTrace} (h : (node "senc_u" [m, k]).Publishable tr) :
    k.Invariant tr ∧ (AppPreds.xencPred "senc_u" m k tr ∨ (m.Publishable tr ∧ k.Publishable tr)) := by
  have hi := (node_Invariant _ _ _).1 h.1
  rw [senc_shape] at hi
  obtain ⟨hargs, hx⟩ := hi
  exact ⟨hargs k (by simp), hx.imp (fun h => h.2.2) id⟩

/-! ## The restricted transition system -/

/-- Each handle gets the attribute `dec` once. -/
def DecOnce (tr : ExecTrace) : Prop :=
  ∀ h i j, ActionAt tr i (LAction.user (Action.Insert ⟪pub "att", h⟫ (pub "dec"))) →
    ActionAt tr j (LAction.user (Action.Insert ⟪pub "att", h⟫ (pub "dec"))) → i = j

/-- **The properties that the steps keep**: three restrictions, and `DecOnce`. -/
def P (tr : ExecTrace) : Prop :=
  set_in tr ∧ predicate_eq tr ∧ Restr_ifIsTrueencSuccck_0_1121111_1 tr ∧ DecOnce tr

theorem P_closed : PrefixClosed P := fun tr1 tr2 hle ⟨h1, h2, h3, h4⟩ =>
  ⟨SetIn.prefixClosed Action.Insert Action.IsIn tr1 tr2 hle h1,
   fun i a b hi => h2 i a b (actionAt_later hle hi),
   fun x n hi => h3 x n (actionAt_later hle hi),
   fun x i j hi hj => h4 x i j (actionAt_later hle hi) (actionAt_later hle hj)⟩

/-! ## What the restrictions give -/

theorem actionAt_lt {T : ProofTrace} {j : Nat} {a : LAction Action} (h : ActionAt T.erase j a) : j < T.length := by
  obtain ⟨r, hr, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt r j _ hr
  rwa [Trace.length_erase] at this

/-- The invariant of an `Insert` logged at `i`. -/
theorem ins_inv {trP : ProofTrace} (hinv : trP.Invariant) {i : Nat} {x v : Bytes}
    (h : ActionAt trP.erase i (LAction.user (Action.Insert x v))) : insOk x v (trP.prefix i) := by
  obtain ⟨ri, -, -, hi⟩ := act_inv hinv h
  exact hi

/-- **A lookup `IsIn(<'key', h>, k)`** (with `set_in`): `k` is the key of `h`, as the last
    `Insert(<'key', h>, k)` says. -/
theorem lookup_key {trP : ProofTrace} (hinv : trP.Invariant) (hP : P trP.erase) {t : Nat} {h k : Bytes}
    (hact : ActionAt trP.erase t (LAction.user (Action.IsIn ⟪pub "key", h⟫ k))) : kOk h k trP := by
  obtain ⟨t2, ⟨h2, -⟩, -⟩ := hP.1 _ _ t hact
  exact kOk_later (Trace.prefix_le trP t2) ((ins_inv hinv h2).1 h rfl)

/-- **A lookup `IsIn(<'att', h>, 'dec')` at `t` has no lookup `IsIn(<'att', h>, 'wrap')` before it.**
    The lookup of `wrap` at `t'` returns an `Insert(<'att', h>, 'wrap')` at `t_w < t'`, made by the
    attacker, who knew `h` then; so `h`'s label was corrupt, and the one `Insert(<'att', h>, 'dec')`
    (`DecOnce`) is before `t_w`. But the lookup of `dec` at `t` returns the last insert before `t`,
    which is at least `t_w` (`set_in`). -/
theorem no_wrap {trP : ProofTrace} (hinv : trP.Invariant) (hP : P trP.erase) {t : Nat} {h : Bytes}
    (hdec : ActionAt trP.erase t (LAction.user (Action.IsIn ⟪pub "att", h⟫ (pub "dec")))) {t' : Nat}
    (ht' : t' < t) (hwrap : ActionAt trP.erase t' (LAction.user (Action.IsIn ⟪pub "att", h⟫ (pub "wrap")))) :
    False := by
  obtain ⟨t2, ⟨h2, -⟩, hall⟩ := hP.1 _ _ t hdec
  obtain ⟨tw, ⟨hw, htw⟩, -⟩ := hP.1 _ _ t' hwrap
  have hle : tw ≤ t2 := by rcases hall tw _ hw with (h | h) | h <;> omega
  have hpub : h.Publishable (trP.prefix tw) := (ins_inv hinv hw).2.2 h rfl rfl
  have hho : hOk h (trP.prefix t2) := (ins_inv hinv h2).2.1 h rfl rfl
  have hl : h.label (trP.prefix tw) = handleLab h := by
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hpub.1),
      ← label_trP (Bytes.wellFormed_of_invariant _ _ hho.1), hho.2]
  have hc : (handleLab h).IsCorrupt (trP.prefix tw).erase := corrupt_of_canFlow (hl ▸ hpub.2)
  obtain ⟨i, hi⟩ := hc
  rw [Trace.erase_prefix] at hi
  obtain ⟨hit, hi'⟩ := actionAt_prefix hi
  have := hP.2.2.2 h i t2 hi' h2
  omega

/-- A secret key with the usage `keyUsage h` has that usage. -/
theorem kOk_usage {h k : Bytes} {tr : ProofTrace} (hk : kOk h k tr) : k.usage tr = keyUsage h := by
  rcases hk.2.2 with hu | hu
  · exact hu
  · rw [hk.2.1] at hu; exact (secret_not_pub hu).elim

/-! ## The rules keep the invariant -/

abbrev L0 (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage :=
  fun _ _ => (fun _ => Label.pub, Usage.nothing)

abbrev LR (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)

set_option hygiene false in
/-- A rule that passes its state on: premise 0's invariant gives each conclusion's (or the
    conclusion's is trivial), and the rule has no actions with invariants and no outputs. -/
local macro "sapic_pass " r:ident : tactic => `(tactic| (
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [$r:ident]⟩⟩
  rule_concs $r
  all_goals first | trivial | exact FactInv.inv_later _ _ _ hle h))

theorem init_ok : RuleInv Init (L0 _) := ⟨by rule_triv Init⟩
theorem p_0__ok : RuleInv p_0_ (L0 _) := ⟨by rule_triv p_0_⟩
theorem p_1__ok : RuleInv p_1_ (L0 _) := ⟨by rule_triv p_1_⟩
theorem p_0_1_ok : RuleInv p_0_1 (L0 _) := ⟨by rule_triv p_0_1⟩
theorem p_0_11_ok : RuleInv p_0_11 (L0 _) := ⟨by rule_triv p_0_11⟩
theorem p_0_111_ok : RuleInv p_0_111 (L0 _) := ⟨by rule_triv p_0_111⟩
theorem p_0_1111111111_ok : RuleInv p_0_1111111111 (L0 _) := ⟨by rule_triv p_0_1111111111⟩
theorem lockh_ok : RuleInv lockh_0_11121 (L0 _) := ⟨by sapic_pass lockh_0_11121⟩
theorem unlockh_ok : RuleInv unlockh_0_1112111 (L0 _) := ⟨by rule_triv unlockh_0_1112111⟩
theorem p_0_11121111_ok : RuleInv p_0_11121111 (L0 _) := ⟨by rule_triv p_0_11121111⟩
theorem lookupatthasa_1_1121_ok : RuleInv lookupatthasa_1_1121 (L0 _) := ⟨by rule_triv lookupatthasa_1_1121⟩
theorem ifadec_1_11211_ok : RuleInv ifadec_1_11211 (L0 _) := ⟨by rule_triv ifadec_1_11211⟩
theorem lookupkeyhask_1_112111_ok : RuleInv lookupkeyhask_1_112111 (L0 _) := ⟨by rule_triv lookupkeyhask_1_112111⟩
theorem ifIsTrueencSuccck_1_1121111_ok : RuleInv ifIsTrueencSuccck_1_1121111 (L0 _) := ⟨by rule_triv ifIsTrueencSuccck_1_1121111⟩
theorem eventDecUsingksdecck_0_11211111_ok : RuleInv eventDecUsingksdecck_0_11211111 (L0 _) :=
  ⟨by sapic_pass eventDecUsingksdecck_0_11211111⟩
theorem p_0_1121111111_ok : RuleInv p_0_1121111111 (L0 _) := ⟨by rule_triv p_0_1121111111⟩
theorem p_0_11211112_ok : RuleInv p_0_11211112 (L0 _) := ⟨by rule_triv p_0_11211112⟩
theorem p_0_1121112_ok : RuleInv p_0_1121112 (L0 _) := ⟨by rule_triv p_0_1121112⟩
theorem p_0_112112_ok : RuleInv p_0_112112 (L0 _) := ⟨by rule_triv p_0_112112⟩
theorem p_0_11212_ok : RuleInv p_0_11212 (L0 _) := ⟨by rule_triv p_0_11212⟩
theorem inhh_0_12_ok : RuleInv inhh_0_12 (L0 _) := ⟨by rule_triv inhh_0_12⟩
theorem lookupatthasa_1_121_ok : RuleInv lookupatthasa_1_121 (L0 _) := ⟨by rule_triv lookupatthasa_1_121⟩
theorem ifawrap_1_1211_ok : RuleInv ifawrap_1_1211 (L0 _) := ⟨by rule_triv ifawrap_1_1211⟩
theorem lookupkeyhask_1_12111_ok : RuleInv lookupkeyhask_1_12111 (L0 _) := ⟨by rule_triv lookupkeyhask_1_12111⟩
theorem lookupkeyhask_1_121111_ok : RuleInv lookupkeyhask_1_121111 (L0 _) := ⟨by rule_triv lookupkeyhask_1_121111⟩
theorem eventWrapkk_0_1211111_ok : RuleInv eventWrapkk_0_1211111 (L0 _) := ⟨by sapic_pass eventWrapkk_0_1211111⟩
theorem p_0_121111111_ok : RuleInv p_0_121111111 (L0 _) := ⟨by rule_triv p_0_121111111⟩
theorem p_0_1211112_ok : RuleInv p_0_1211112 (L0 _) := ⟨by rule_triv p_0_1211112⟩
theorem p_0_121112_ok : RuleInv p_0_121112 (L0 _) := ⟨by rule_triv p_0_121112⟩
theorem p_0_12112_ok : RuleInv p_0_12112 (L0 _) := ⟨by rule_triv p_0_12112⟩
theorem p_0_1212_ok : RuleInv p_0_1212 (L0 _) := ⟨by rule_triv p_0_1212⟩

/-! ### Creating a key -/

/-- `new h`: the handle's label. -/
theorem newh_ok : RuleInv newh_0_1111 (fun _ _ => (fun x => handleLab x, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newh_0_1111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newh_0_1111]⟩⟩
  rule_concs newh_0_1111
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨hi, hl⟩⟩

/-- `new k`: a secret key, with the usage of its handle. -/
theorem newk_ok : RuleInv newk_0_11111 (fun σ _ => (fun _ => Label.secret, keyUsage σ.«h.1»)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 : hOk σ.«h.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newk_0_11111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newk_0_11111]⟩⟩
  rule_concs newk_0_11111
  exact ⟨hOk_later hle h1, lift3 hle (hfr 0 (by decide))⟩⟩

theorem eventNewKey_ok : RuleInv eventNewKeyhk_0_111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : hOk σ.«h.1» tr ∧ kOk σ.«h.1» σ.«k.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ => ⟨?_, by simp [eventNewKeyhk_0_111111]⟩⟩
  · simp only [eventNewKeyhk_0_111111, List.mem_singleton] at ha
    subst ha
    exact h1.2
  · rule_concs eventNewKeyhk_0_111111
    exact ⟨hOk_later hle h1.1, kOk_later hle h1.2⟩⟩

theorem insertKey_ok : RuleInv insertkeyhk_0_1111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : hOk σ.«h.1» tr ∧ kOk σ.«h.1» σ.«k.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ => ⟨?_, by simp [insertkeyhk_0_1111111]⟩⟩
  · simp only [insertkeyhk_0_1111111, List.mem_singleton] at ha
    subst ha
    refine ⟨fun h he => (pair_inj.1 he).2 ▸ h1.2, fun h he _ => absurd (pair_inj.1 he).1 (pub_ne (by decide)),
      fun h he _ => absurd (pair_inj.1 he).1 (pub_ne (by decide))⟩
  · rule_concs insertkeyhk_0_1111111
    exact ⟨hOk_later hle h1.1, kOk_later hle h1.2⟩⟩

theorem insertDec_ok : RuleInv insertatthdec_0_11111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : hOk σ.«h.1» tr ∧ kOk σ.«h.1» σ.«k.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ hlog => ⟨?_, by simp [insertatthdec_0_11111111]⟩⟩
  · simp only [insertatthdec_0_11111111, List.mem_singleton] at ha
    subst ha
    refine ⟨fun h he => absurd (pair_inj.1 he).1 (pub_ne (by decide)), fun h he _ => (pair_inj.1 he).2 ▸ h1.1,
      fun h _ hv => absurd hv (pub_ne (by decide))⟩
  · rule_concs insertatthdec_0_11111111
    exact ⟨hOk_later hle h1.1, kOk_later hle h1.2,
      actionAt_of_logged hlog (a := Action.Insert ⟪pub "att", σ.«h.1»⟫ (pub "dec")) (by simp [insertatthdec_0_11111111])⟩⟩

/-- `out(h)`, after `Insert(<'att', h>, 'dec')`: `h`'s label is corrupt. -/
theorem outh_ok : RuleInv outh_0_111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : hOk σ.«h.1» tr ∧ kOk σ.«h.1» σ.«k.1» tr ∧ (handleLab σ.«h.1»).IsCorrupt tr.erase :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outh_0_111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outh_0_111111111
    trivial
  · intro m hm
    simp only [outh_0_111111111, List.mem_singleton] at hm
    subst hm
    obtain ⟨hi, hl⟩ := hOk_later hle h1.1
    have hc := (handleLab σ.«h.1»).isCorrupt_mono _ _ (Trace.erase.mono _ _ hle) h1.2.2
    exact ⟨hi, by rw [hl]; exact fun trL hleL _ => (handleLab σ.«h.1»).isCorrupt_mono _ _ hleL hc⟩⟩

/-! ### The attacker sets the attribute `wrap` -/

theorem inh_ok : RuleInv inh_0_1112 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h2 := hprems (Prem.linear (LFact.In σ.«h.2»)) (by simp [inh_0_1112])
  simp only [Prem.fact, stateInv_In] at h2
  refine ⟨by simp [eventInv_mkInstance, inh_0_1112, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inh_0_1112]⟩⟩
  rule_concs inh_0_1112
  exact pub_later hle h2⟩

theorem insertWrap_ok : RuleInv insertatthwrap_0_111211 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : σ.«h.2».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ => ⟨?_, by simp [insertatthwrap_0_111211]⟩⟩
  · simp only [insertatthwrap_0_111211, List.mem_singleton] at ha
    subst ha
    refine ⟨fun h he => absurd (pair_inj.1 he).1 (pub_ne (by decide)), fun h _ hv => absurd hv (pub_ne (by decide)),
      fun h he _ => (pair_inj.1 he).2 ▸ h1⟩
  · rule_concs insertatthwrap_0_111211
    trivial⟩

/-! ### Decryption -/

theorem inhc_ok : RuleInv inhc_0_112 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.«h.3», σ.«c.1»⟫)) (by simp [inhc_0_112])
  simp only [Prem.fact, stateInv_In] at h2
  refine ⟨by simp [eventInv_mkInstance, inhc_0_112, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inhc_0_112]⟩⟩
  rule_concs inhc_0_112
  exact pub_later hle (tuple_args_pub h2 (by simp) σ.«c.1» (by simp))⟩

/-- **`lookup <'att', h> as a`**: if `a` is `dec`, no lookup of `h`'s attribute `wrap` came before
    (`no_wrap`), and `c` was received before. -/
theorem lookupAttDec_ok : RuleInvR P lookupatthasa_0_1121 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have hc : σ.«c.1».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupatthasa_0_1121, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupatthasa_0_1121]⟩⟩
  rule_concs lookupatthasa_0_1121
  refine ⟨tr, hle, hc, fun ha ⟨t', ht'⟩ => ?_⟩
  have hdec := actionAt_of_loggedAt hlog (a := Action.IsIn ⟪pub "att", σ.«h.3»⟫ σ.«a.1»)
    (by simp [lookupatthasa_0_1121])
  rw [ha] at hdec
  exact no_wrap hinv' hP hdec (actionAt_lt ht') (actionAt_later (Trace.erase.mono _ _ hle) ht')⟩

/-- `if a = 'dec'` (`predicate_eq`). -/
theorem ifadec_ok : RuleInvR P ifadec_0_11211 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : decOkIf σ.«a.1» σ.«c.1» σ.«h.3» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifadec_0_11211, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifadec_0_11211]⟩⟩
  rule_concs ifadec_0_11211
  have he : σ.«a.1» = pub "dec" := hP.2.1 _ _ _ (actionAt_of_loggedAt hlog (by simp [ifadec_0_11211]))
  obtain ⟨tr0, h0, hc, hn⟩ := decOkIf_later hle h1
  exact ⟨tr0, h0, hc, hn he⟩⟩

/-- `lookup <'key', h> as k` (`set_in`): `k` is `h`'s key. -/
theorem lookupKeyDec_ok : RuleInvR P lookupkeyhask_0_112111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : decOk σ.«c.1» σ.«h.3» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupkeyhask_0_112111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupkeyhask_0_112111]⟩⟩
  rule_concs lookupkeyhask_0_112111
  exact ⟨decOk_later hle h1, lookup_key hinv' hP (actionAt_of_loggedAt hlog (by simp [lookupkeyhask_0_112111]))⟩⟩

/-- `if IsTrue(encSucc(c, k))` (the restriction of the `if`): `c` encrypts some `m` under `k`. -/
theorem ifIsTrue_ok : RuleInvR P ifIsTrueencSuccck_0_1121111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : decOk σ.«c.1» σ.«h.3» tr ∧ kOk σ.«h.3» σ.«k.2» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifIsTrueencSuccck_0_1121111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifIsTrueencSuccck_0_1121111]⟩⟩
  rule_concs ifIsTrueencSuccck_0_1121111
  have he := hP.2.2.1 _ _ (actionAt_of_loggedAt hlog
    (a := Action.Restr_ifIsTrueencSuccck_0_1121111_1 encSucc(σ.«c.1», σ.«k.2»)) (by simp [ifIsTrueencSuccck_0_1121111]))
  rw [htrue] at he
  obtain ⟨m, hm⟩ := app_encSucc_true he
  exact ⟨decOk_later hle h1.1, kOk_later hle h1.2, m, hm.symm⟩⟩

/-- **`out(sdec(c, k))`**: `c = senc(m, k)` was publishable when it was received, and then no
    lookup of `h`'s attribute `wrap` had been made; so it was no honest encryption under `k`
    (whose encryption predicate needs such a lookup), and `m` was publishable. -/
theorem outsdec_ok : RuleInv outsdecck_0_112111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : decOk σ.«c.1» σ.«h.3» tr ∧ kOk σ.«h.3» σ.«k.2» tr ∧ sencOk σ.«c.1» σ.«k.2» :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outsdecck_0_112111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outsdecck_0_112111111
    trivial
  · intro o ho
    simp only [outsdecck_0_112111111, List.mem_singleton] at ho
    subst ho
    obtain ⟨⟨tr0, h0, hc, hn⟩, hk, ⟨m, hm⟩⟩ := h1
    have hle0 := Trace.le_trans _ _ _ h0 hle
    rw [← hm, app_sdec]
    rw [← hm] at hc
    obtain ⟨hki0, he | ⟨hmp, -⟩⟩ := senc_inv' hc
    · exfalso
      have hu : σ.«k.2».usage tr0 = keyUsage σ.«h.3» := by
        rw [Bytes.usage.mono _ tr0 tr' hle0 (Bytes.wellFormed_of_invariant _ _ hki0)]
        exact kOk_usage (kOk_later hle hk)
      exact hn (he σ.«h.3» hu)
    · exact pub_later hle0 hmp⟩

/-! ### Wrapping -/

theorem lookupAttWrap_ok : RuleInv lookupatthasa_0_121 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, lookupatthasa_0_121, ActInv.inv], fun tr' hle _ hlog =>
    ⟨?_, by simp [lookupatthasa_0_121]⟩⟩
  rule_concs lookupatthasa_0_121
  exact actionAt_of_logged hlog (a := Action.IsIn ⟪pub "att", σ.«h1.1»⟫ σ.«a1.1») (by simp [lookupatthasa_0_121])⟩

/-- `if a1 = 'wrap'` (`predicate_eq`). -/
theorem ifawrap_ok : RuleInvR P ifawrap_0_1211 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : ∃ i, ActionAt tr.erase i (LAction.user (Action.IsIn ⟪pub "att", σ.«h1.1»⟫ σ.«a1.1»)) :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifawrap_0_1211, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifawrap_0_1211]⟩⟩
  rule_concs ifawrap_0_1211
  have he : σ.«a1.1» = pub "wrap" := hP.2.1 _ _ _ (actionAt_of_loggedAt hlog (by simp [ifawrap_0_1211]))
  obtain ⟨i, hi⟩ := h1
  rw [he] at hi
  exact ⟨i, actionAt_later (Trace.erase.mono _ _ hle) hi⟩⟩

theorem lookupKey1_ok : RuleInvR P lookupkeyhask_0_12111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : Wrapped σ.«h1.1» tr.erase := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupkeyhask_0_12111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupkeyhask_0_12111]⟩⟩
  rule_concs lookupkeyhask_0_12111
  exact ⟨h1.later (Trace.erase.mono _ _ hle),
    lookup_key hinv' hP (actionAt_of_loggedAt hlog (by simp [lookupkeyhask_0_12111]))⟩⟩

theorem lookupKey2_ok : RuleInvR P lookupkeyhask_0_121111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : Wrapped σ.«h1.1» tr.erase ∧ kOk σ.«h1.1» σ.«k1.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupkeyhask_0_121111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupkeyhask_0_121111]⟩⟩
  rule_concs lookupkeyhask_0_121111
  exact ⟨h1.1.later (Trace.erase.mono _ _ hle), kOk_later hle h1.2,
    lookup_key hinv' hP (actionAt_of_loggedAt hlog (by simp [lookupkeyhask_0_121111]))⟩⟩

/-- **`out(senc(k2, k1))`**: an honest encryption under `k1`, after the lookup of `h1`'s attribute
    `wrap`. -/
theorem outsenc_ok : RuleInv outsenckk_0_12111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : Wrapped σ.«h1.1» tr.erase ∧ kOk σ.«h1.1» σ.«k1.1» tr ∧ kOk σ.«h2.1» σ.«k2.1» tr :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outsenckk_0_12111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outsenckk_0_12111111
    trivial
  · intro o ho
    simp only [outsenckk_0_12111111, List.mem_singleton] at ho
    subst ho
    have hw := h1.1.later (Trace.erase.mono _ _ hle)
    have hk1 := kOk_later hle h1.2.1
    have hk2 := kOk_later hle h1.2.2
    rw [hsenc]
    refine senc_pub hk2.1 hk1.1 (.inl ⟨by rw [hk2.2.1, hk1.2.1]; exact Label.canFlow_refl _ _,
      by rw [hk2.2.1, hk1.2.1]; exact Label.canFlow_refl _ _, ?_⟩)
    intro h hu
    rw [kOk_usage hk1] at hu
    rw [← keyUsage_inj hu]
    exact hw⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init_ok.toR⟩
  · exact ⟨_, p_0__ok.toR⟩
  · exact ⟨_, p_1__ok.toR⟩
  · exact ⟨_, p_0_1_ok.toR⟩
  · exact ⟨_, p_0_11_ok.toR⟩
  · exact ⟨_, p_0_111_ok.toR⟩
  · exact ⟨_, newh_ok.toR⟩
  · exact ⟨_, newk_ok.toR⟩
  · exact ⟨_, eventNewKey_ok.toR⟩
  · exact ⟨_, insertKey_ok.toR⟩
  · exact ⟨_, insertDec_ok.toR⟩
  · exact ⟨_, outh_ok.toR⟩
  · exact ⟨_, p_0_1111111111_ok.toR⟩
  · exact ⟨_, inh_ok.toR⟩
  · exact ⟨_, lockh_ok.toR⟩
  · exact ⟨_, insertWrap_ok.toR⟩
  · exact ⟨_, unlockh_ok.toR⟩
  · exact ⟨_, p_0_11121111_ok.toR⟩
  · exact ⟨_, inhc_ok.toR⟩
  · exact ⟨_, lookupAttDec_ok⟩
  · exact ⟨_, lookupatthasa_1_1121_ok.toR⟩
  · exact ⟨_, ifadec_ok⟩
  · exact ⟨_, ifadec_1_11211_ok.toR⟩
  · exact ⟨_, lookupKeyDec_ok⟩
  · exact ⟨_, lookupkeyhask_1_112111_ok.toR⟩
  · exact ⟨_, ifIsTrue_ok⟩
  · exact ⟨_, ifIsTrueencSuccck_1_1121111_ok.toR⟩
  · exact ⟨_, eventDecUsingksdecck_0_11211111_ok.toR⟩
  · exact ⟨_, outsdec_ok.toR⟩
  · exact ⟨_, p_0_1121111111_ok.toR⟩
  · exact ⟨_, p_0_11211112_ok.toR⟩
  · exact ⟨_, p_0_1121112_ok.toR⟩
  · exact ⟨_, p_0_112112_ok.toR⟩
  · exact ⟨_, p_0_11212_ok.toR⟩
  · exact ⟨_, inhh_0_12_ok.toR⟩
  · exact ⟨_, lookupAttWrap_ok.toR⟩
  · exact ⟨_, lookupatthasa_1_121_ok.toR⟩
  · exact ⟨_, ifawrap_ok⟩
  · exact ⟨_, ifawrap_1_1211_ok.toR⟩
  · exact ⟨_, lookupKey1_ok⟩
  · exact ⟨_, lookupkeyhask_1_12111_ok.toR⟩
  · exact ⟨_, lookupKey2_ok⟩
  · exact ⟨_, lookupkeyhask_1_121111_ok.toR⟩
  · exact ⟨_, eventWrapkk_0_1211111_ok.toR⟩
  · exact ⟨_, outsenc_ok.toR⟩
  · exact ⟨_, p_0_121111111_ok.toR⟩
  · exact ⟨_, p_0_1211112_ok.toR⟩
  · exact ⟨_, p_0_121112_ok.toR⟩
  · exact ⟨_, p_0_12112_ok.toR⟩
  · exact ⟨_, p_0_1212_ok.toR⟩

/-! ## `DecOnce`, with the origin lemmas -/

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "rule_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, p_0_, p_1_, p_0_1, p_0_11, p_0_111, newh_0_1111, newk_0_11111, eventNewKeyhk_0_111111,
    insertkeyhk_0_1111111, insertatthdec_0_11111111, outh_0_111111111, p_0_1111111111, inh_0_1112,
    lockh_0_11121, insertatthwrap_0_111211, unlockh_0_1112111, p_0_11121111, inhc_0_112, lookupatthasa_0_1121, lookupatthasa_1_1121, ifadec_0_11211,
    ifadec_1_11211, lookupkeyhask_0_112111, lookupkeyhask_1_112111, ifIsTrueencSuccck_0_1121111, ifIsTrueencSuccck_1_1121111,
    eventDecUsingksdecck_0_11211111, outsdecck_0_112111111, p_0_1121111111, p_0_11211112, p_0_1121112, p_0_112112,
    p_0_11212, inhh_0_12, lookupatthasa_0_121, lookupatthasa_1_121, ifawrap_0_1211, ifawrap_1_1211,
    lookupkeyhask_0_12111, lookupkeyhask_1_12111, lookupkeyhask_0_121111, lookupkeyhask_1_121111,
    eventWrapkk_0_1211111, outsenckk_0_12111111, p_0_121111111, p_0_1211112, p_0_121112, p_0_12112, p_0_1212,
    pair_inj, pub_eq_pub] at $hm:ident; done)))

/-- **Each handle gets the attribute `dec` once**: only the step that creates the handle inserts
    it, and two such steps with the same (fresh) handle are one (`unique_h.1`, D82). -/
theorem decOnce {tr : ExecTrace} (h : tr.Reachable transition) (hlin : Linear Action tr) : DecOnce tr := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  intro x i j hi hj
  obtain ⟨p, r, σ, hs, hstep, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases hstep hm
  obtain ⟨p', r', σ', hs', hstep', rfl, hm'⟩ := step_of trace_disjoint hes hj
  rule_cases hstep' hm'
  simp only [insertatthdec_0_11111111, List.mem_singleton, Action.Insert.injEq, pair_inj, true_and, and_true] at hm hm'
  have := insertatthdec_0_11111111.«unique_h.1» hes hl hstep hstep' (hm.symm.trans hm')
  omega

/-! ## The lemma -/

/-- **`cannot_obtain_key`**: the key `k` of `NewKey(h, k)` is secret, and `K(k)` would make it
    publishable. -/
theorem cannot_obtain_key_proof : cannot_obtain_key := by
  rintro tr h hlin ⟨hr0, -, hsetin, -, hpeq, -, -, -, -⟩ ⟨i, j, hh, k, hNK, hK⟩
  obtain ⟨trP, rfl, hinv⟩ :=
    invariant_of_restricted rules P P_closed rules_ok _ h ⟨hsetin, hpeq, hr0, decOnce h hlin⟩
  obtain ⟨-, -, -, hki, hkl, -⟩ := act_inv hinv hNK
  exact not_K_of_secret hinv hki hkl hK

end DecWrapDestr

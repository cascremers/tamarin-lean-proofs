/-
  Design document §16 (D69): `KAS_key_secrecy` of `examples/csf12/DH2_original.spthy` (a
  Diffie-Hellman variant of NIST's KAS2, in its original model, a restricted eCK), proven with
  Bob DyLean's methodology.

  DH2 never sends a half-key `g^m` itself: the initiator sends `XB = (g^lkR)^m1`, the responder
  `YA = (g^lkI)^m2`, and the key is `KDF(<g^m1, g^m2, I, R, XB, YA>)`. So `g^m1` is secret until
  `m1` or the peer's key is revealed, which the default Diffie-Hellman labels (every `g^x` public,
  D56) cannot express. The theory declares its public powers instead (`pubPow`, D69):
  * `g^l` for a long-term key `l` (the fresh value of an instance without actions,
    `Register_pk`);
  * a sent half-key `g^(l*s)`, once the `Sid` of the session `s` names it;
  * `g^s`, once the session `s` sent its half-key and its peer's key is revealed.
  Dropping known atoms keeps a public power public (`dh_drop`): from `g^(l*s)` with `l` revealed,
  `g^s`. The labels: long-term keys are corrupt once `LtkRev` of their agent is logged, a
  session's exponent once `EphkRev` of it is; `MAC` is a MAC whose predicate is the `Sid` of the
  session that MACs, `KDF` a key derivation whose label is corrupt also once a session that accepted
  the key revealed it.

  The key is known only if both `g^m1` and `g^m2` (as the test session computes them) are, or a
  session that accepted it revealed it. With a matching session, `g^m1` needs `m1` or `B`'s key,
  and the other half (`YA^inv(lkI)` with the matching `YA = g^(lI'*m2)`) needs `m2` or `A`'s key
  (`half_rev`); the lemma's conditions exclude each pair. Without one, the MAC the test session
  checked was made under a key that was corrupt when it accepted, which needs a reveal that the
  lemma excludes when no session matches. A revealed session with the same key is the test session
  or matching.

  No hypotheses (D70): the disjointness of values (for the normal forms of powers) and of trace
  entries (for `match_same_event`) is proven for this theory (`#tamarin_disjointness`).
-/
import Distribution.examples.csf12.DH2_original.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace DH2_original

#tamarin_proof_traces roles [("MAC", Tamarin.Role.mac), ("KDF", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## One instance per session (D66) -/

/-- **The `Match` actions of a session are those of one rule instance**: an initiator's (of
    `Init_2`, which consumes the linear `Init_1` fact of its exponent, stored once) or a
    responder's (of `Resp_1`, which generates its exponent). -/
theorem match_same_event (hd : TraceDisjoint Fact Action) {tr : ExecTrace} (hr : tr.Reachable transition)
    (hlin : Linear Action tr) {i i' : Nat} {s ms ms' : Bytes}
    (h : ActionAt tr i (LAction.user (Action.Match s ms))) (h' : ActionAt tr i' (LAction.user (Action.Match s ms'))) :
    i = i' := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  have key : ∀ x ms0, ActionAt (build es) x (.user (Action.Match s ms0)) →
      (∃ pre σ hs, StepAt rules es pre Resp_1 σ hs ∧ x = pre.length + 1 ∧ s = freshValue (pre.length + 0) 32) ∨
      (∃ ri h0 pre0 σ0 hs0, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some h0 ∧
        StepAt rules es pre0 Init_1 σ0 hs0 ∧ h0 = pre0.length + Init_1.nFresh + 1 + 0 ∧ s = freshValue (pre0.length + 0) 32) := by
    intro x ms0 hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Register_pk] at hact
    · simp [Init_1] at hact
    · simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Match.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      exact .inl ⟨pre, σ, hs, hstep, rfl, freshVec_get _ _ 0 (by decide)⟩
    · simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Match.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl2 : hs.length = 2 := by have := hstep.checks.1; simpa [Init_2] using this
      match hs, hl2 with
      | [h1, h2], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.Init_1 σ.m1 σ.I σ.R σ.ltkI σ.X σ.XB)), h1)
          (by simp [Init_2])
        obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hst
        rcases mem_rules hstep0.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [Register_pk, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
          | 1, _ => simp at hf
        · simp only [Init_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ =>
            simp only [List.getElem_cons_zero, Fact.Init_1.injEq] at hf
            refine .inr ⟨_, _, pre0, σ0, hs0, hri, by simp [Rule.instAt, mkInstance, Init_2, Prem.isLinear],
              hstep0, rfl, ?_⟩
            (rw [← hf.1]; try dsimp only [Init_1.X, Init_1.XB, Init_1.m1, Init_1.pkR]; rw [freshVec_get _ _ 0 (by decide)])
          | 1, _ => simp at hf
        · simp only [Resp_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
          | 1, _ => simp at hf
        · simp [Init_2] at hc hf
        · simp [Resp_2] at hc hf
        · simp [Sessk_reveal] at hc
        · simp [Ltk_reveal] at hc
        · simp [Ephk_reveal] at hc
    · simp [Resp_2] at hact
    · simp [Sessk_reveal] at hact
    · simp [Ltk_reveal] at hact
    · simp [Ephk_reveal] at hact
  rcases key i ms h with ⟨pre, σ, hs, hst, rfl, hs1⟩ | ⟨ri, h0, pre0, σ0, hs0, hri, hlin0, hst0, rfl, hs1⟩ <;>
    rcases key i' ms' h' with ⟨pre', σ', hs', hst', rfl, hs1'⟩ | ⟨ri', h0', pre0', σ0', hs0', hri', hlin0', hst0', rfl, hs1'⟩
  · obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hs1.symm.trans hs1')
    rw [hp]
  · exact absurd (hs1.symm.trans hs1') (hst.fresh_ne rule_names_nodup hst0' (by decide) (by decide) (by decide))
  · exact absurd (hs1.symm.trans hs1') (hst0.fresh_ne rule_names_nodup hst' (by decide) (by decide) (by decide))
  · obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hst0' (by decide) (by decide) (hs1.symm.trans hs1')
    rw [hp] at hlin0
    exact (hl i i' 0 0 _ ri ri' hri hri' hlin0 hlin0').1

/-! ## Labels, usages, and the public powers -/

/-- The label of `A`'s long-term keys: corrupt once `LtkRev(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkRev A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "DH2Ltk", tag := "", data := some A }

/-- The label of a session's exponent `s`: corrupt once `EphkRev(s)` is logged. -/
def ephLabel (s : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.EphkRev s))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

/-- A session's exponent, raised (in its half-key) to a key of the peer `P`. -/
def ephUsage (P : Bytes) : Usage := { type := "DH2Eph", tag := "", data := some P }

/-- The session `tid` accepted the key `k`. -/
def derived (tr : ExecTrace) (tid k : Bytes) : Prop := ∃ j A B, ActionAt tr j (LAction.user (Action.Accept tid A B k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {tid k : Bytes} (h : derived tr1 tid k) :
    derived tr2 tid k :=
  let ⟨j, A, B, h⟩ := h; ⟨j, A, B, actionAt_later hle h⟩

/-- Corrupt once a session that accepted the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧ derived tr tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, hi, hd⟩ => ⟨tid, i, actionAt_later hle hi, derived_later hle hd⟩

/-- An honest MAC: a responder's `<'Resp', R, I, YA, XB>` after its `Sid`, or an initiator's
    `<'Init', I, R, XB, YA>` after its first `Sid`. -/
def macOk (m : Bytes) (tr : ExecTrace) : Prop :=
  (∃ ss R I YA XB j, m = ⟪pub "Resp", R, I, YA, XB⟫ ∧
    ActionAt tr j (LAction.user (Action.Sid ss R I ⟪R, I, pub "Resp", YA, XB⟫))) ∨
  (∃ ss I R XB YA j, m = ⟪pub "Init", I, R, XB, YA⟫ ∧
    ActionAt tr j (LAction.user (Action.Sid ss I R ⟪I, R, pub "Init", XB⟫)))

theorem macOk_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {m : Bytes} (h : macOk m tr1) : macOk m tr2 := by
  rcases h with ⟨ss, R, I, YA, XB, j, hm, hj⟩ | ⟨ss, I, R, XB, YA, j, hm, hj⟩
  · exact .inl ⟨ss, R, I, YA, XB, j, hm, actionAt_later hle hj⟩
  · exact .inr ⟨ss, I, R, XB, YA, j, hm, actionAt_later hle hj⟩

/-- `l` is a long-term key: the fresh value of the rule instance right after it, which has no
    actions (`Register_pk`; the other rules with fresh values have actions). -/
def regAt (E : ExecTrace) (l : Bytes) : Prop :=
  ∃ (t : Nat) (ri : RuleInstance Action), l = freshAt t ∧ E.EventLoggedAt ri (t + 1) ∧ ri.actions = []

theorem regAt_later {E1 E2 : ExecTrace} (hle : E1 ≤ E2) {l : Bytes} (h : regAt E1 l) : regAt E2 l :=
  let ⟨t, ri, h1, h2, h3⟩ := h; ⟨t, ri, h1, Trace.EventLoggedAt.mono ri _ _ _ hle h2, h3⟩

/-- `f` and `x` have the same exponents. -/
def FwEq (f x : Bytes) : Prop := ∀ a, fw (dhFactors f) a = fw (dhFactors x) a

/-- The session `s` sent the half-key `X`, raised to a key of its peer `P`: its first `Sid` names
    it. -/
def sentHalf (E : ExecTrace) (s P X : Bytes) : Prop :=
  ∃ A j, ActionAt E j (LAction.user (Action.Sid s A P ⟪A, P, pub "Init", X⟫)) ∨
    ∃ Z, ActionAt E j (LAction.user (Action.Sid s A P ⟪A, P, pub "Resp", X, Z⟫))

theorem sentHalf_later {E1 E2 : ExecTrace} (hle : E1 ≤ E2) {s P X : Bytes} (h : sentHalf E1 s P X) :
    sentHalf E2 s P X := by
  obtain ⟨A, j, h | ⟨Z, h⟩⟩ := h
  · exact ⟨A, j, .inl (actionAt_later hle h)⟩
  · exact ⟨A, j, .inr ⟨Z, actionAt_later hle h⟩⟩

/-- **The public powers of DH2** (D69): `g^f` is public for `f` a long-term key, a sent half-key
    `l*s`, or the exponent `s` of a session that sent its half-key, once its peer's key is
    revealed. -/
def pubPow (f : Bytes) : Label where
  IsCorrupt E := (∃ l, FwEq f l ∧ dhFactors l = [(l, 1)] ∧ regAt E l) ∨
    (∃ s P X x, sentHalf E s P X ∧ X = node "exp" [pub "g", x] ∧ FwEq f x) ∨
    (∃ s P X, sentHalf E s P X ∧ dhFactors s = [(s, 1)] ∧
      (∃ i, ActionAt E i (LAction.user (Action.LtkRev P))) ∧ FwEq f s)
  isCorrupt_mono _ _ hle := fun h => by
    rcases h with ⟨l, h1, h2, h3⟩ | ⟨s, P, X, x, h1, h2, h3⟩ | ⟨s, P, X, h1, h2, ⟨i, hi⟩, h3⟩
    · exact .inl ⟨l, h1, h2, regAt_later hle h3⟩
    · exact .inr (.inl ⟨s, P, X, x, sentHalf_later hle h1, h2, h3⟩)
    · exact .inr (.inr ⟨s, P, X, sentHalf_later hle h1, h2, ⟨i, actionAt_later hle hi⟩, h3⟩)

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  macPred _ m tr := macOk m tr.erase
  kdfLabel _ args := revLabel (node "KDF" args)
  dhPub := pubPow

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ _ hle h
    exact macOk_later (Trace.erase.mono _ _ hle) h

theorem pubPow_K {f l : Bytes} {E : ExecTrace} (h1 : FwEq f l) (h2 : dhFactors l = [(l, 1)]) (h3 : regAt E l) :
    (AppPreds.dhPub f).IsCorrupt E := Or.inl ⟨l, h1, h2, h3⟩

theorem pubPow_S {f s P X x : Bytes} {E : ExecTrace} (h1 : sentHalf E s P X) (h2 : X = node "exp" [pub "g", x])
    (h3 : FwEq f x) : (AppPreds.dhPub f).IsCorrupt E := Or.inr (Or.inl ⟨s, P, X, x, h1, h2, h3⟩)

theorem pubPow_M {f s P X : Bytes} {E : ExecTrace} (h1 : sentHalf E s P X) (h2 : dhFactors s = [(s, 1)])
    (h3 : ∃ i, ActionAt E i (LAction.user (Action.LtkRev P))) (h4 : FwEq f s) : (AppPreds.dhPub f).IsCorrupt E :=
  Or.inr (Or.inr ⟨s, P, X, h1, h2, h3, h4⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

def ltkOk (l A : Bytes) (tr : ProofTrace) : Prop :=
  (l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr) ∧ dhFactors l = [(l, 1)] ∧ regAt tr.erase l

theorem ltkOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {l A : Bytes} (h : ltkOk l A tr1) : ltkOk l A tr2 :=
  ⟨lift3 hle h.1, h.2.1, regAt_later (Trace.erase.mono _ _ hle) h.2.2⟩

/-- A session's exponent `s`, for the peer `P`. -/
def ephOk (s P : Bytes) (tr : ProofTrace) : Prop :=
  (s.Invariant tr ∧ s.label tr = ephLabel s ∧ s.HasUsage (ephUsage P) tr) ∧ dhFactors s = [(s, 1)]

theorem ephOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {s P : Bytes} (h : ephOk s P tr1) : ephOk s P tr2 :=
  ⟨lift3 hle h.1, h.2⟩

/-- `s` is the fresh value of a rule instance with actions, right after it. -/
def ephPos (E : ExecTrace) (s : Bytes) : Prop :=
  ∃ (t : Nat) (ri : RuleInstance Action), s = freshAt t ∧ E.EventLoggedAt ri (t + 1) ∧ ri.actions ≠ []

theorem ephPos_later {E1 E2 : ExecTrace} (hle : E1 ≤ E2) {s : Bytes} (h : ephPos E1 s) : ephPos E2 s :=
  let ⟨t, ri, h1, h2, h3⟩ := h; ⟨t, ri, h1, Trace.EventLoggedAt.mono ri _ _ _ hle h2, h3⟩

/-- The half-key `g^(l*s)`, in normal form. -/
abbrev hx2 (l s : Bytes) : Bytes := node "exp" [pub "g", mkMult [l, s]]

/-- `Sid(s, A, B, ms)`: `ms` contains the half-key of `s` for a key of `B`. At the instance that
    generates `s`, `s` is the last fresh value; later, that instance is in the trace. -/
def sidOk (s A B ms : Bytes) (tr : ProofTrace) : Prop :=
  ∃ l, ltkOk l B tr ∧ ephOk s B tr ∧
    (∃ t, s = freshAt t ∧ (t + 1 = tr.length ∨
      ∃ ri : RuleInstance Action, tr.erase.EventLoggedAt ri (t + 1) ∧ ri.actions ≠ [])) ∧
    (ms = ⟪A, B, pub "Init", hx2 l s⟫ ∨ (∃ YA, ms = ⟪A, B, pub "Init", hx2 l s, YA⟫) ∨
      ∃ XB, ms = ⟪A, B, pub "Resp", hx2 l s, XB⟫)

/-- The actions of a responder's `Resp_1` instance. -/
def respActs (s R I YA XB : Bytes) : List (LAction Action) :=
  [LAction.user (Action.Sid s R I ⟪R, I, pub "Resp", YA, XB⟫),
   LAction.user (Action.Match s ⟪I, R, pub "Init", XB⟫), LAction.user (Action.EphKey s s)]

/-- The initiator `s` accepted `k = KDF(<g^s, YA^inv(lkI), I, R, XB, YA>)`, in an instance with
    the actions `acts`, after its first `Sid` and checking the MAC of `<'Resp', R, I, YA, XB>`. -/
def accI (s I R k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ X XB YA lkI lR, X = pub "g" ^ₜ s ∧ XB = hx2 lR s ∧
    k = KDF(⟪X, YA ^ₜ inv(lkI), I, R, XB, YA⟫) ∧
    ephOk s R tr ∧ ephPos tr.erase s ∧ ltkOk lkI I tr ∧ ltkOk lR R tr ∧
    acts = [LAction.user (Action.Sid s I R ⟪I, R, pub "Init", XB, YA⟫),
      LAction.user (Action.Match s ⟪R, I, pub "Resp", YA, XB⟫), LAction.user (Action.Accept s I R k)] ∧
    (∃ j, ActionAt tr.erase j (LAction.user (Action.Sid s I R ⟪I, R, pub "Init", XB⟫))) ∧
    (macOk ⟪pub "Resp", R, I, YA, XB⟫ tr.erase ∨ k.Publishable tr)

/-- The responder `s` accepted `k = KDF(<XB^inv(lkR), g^s, I, R, XB, YA>)`, after its `Resp_1`
    instance and checking the MAC of `<'Init', I, R, XB, YA>`. -/
def accR (s R I k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ XB YA lkR lI, YA = hx2 lI s ∧
    k = KDF(⟪XB ^ₜ inv(lkR), pub "g" ^ₜ s, I, R, XB, YA⟫) ∧
    ephOk s I tr ∧ ephPos tr.erase s ∧ ltkOk lkR R tr ∧ ltkOk lI I tr ∧
    (∃ (j : Nat) (ri : RuleInstance Action), tr.erase.EventLoggedAt ri j ∧ ri.actions = respActs s R I YA XB) ∧
    (macOk ⟪pub "Init", I, R, XB, YA⟫ tr.erase ∨ k.Publishable tr)

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => ltkOk l A tr
    | .Pk A p => ∃ l, p = pub "g" ^ₜ l ∧ ltkOk l A tr
    | .Init_1 m I R l X XB => ltkOk l I tr ∧ X = pub "g" ^ₜ m ∧ ephOk m R tr ∧ ephPos tr.erase m ∧
        ∃ lR, XB = hx2 lR m ∧ ltkOk lR R tr ∧
          ∃ j, ActionAt tr.erase j (LAction.user (Action.Sid m I R ⟪I, R, pub "Init", XB⟫))
    | .Ephk s ek => ek = s ∧ ∃ P, ephOk s P tr
    | .Resp_1 m I R YA XB tagA k => ∃ lkR lI, ltkOk lkR R tr ∧ ltkOk lI I tr ∧ ephOk m I tr ∧ ephPos tr.erase m ∧
        YA = hx2 lI m ∧
        k = KDF(⟪XB ^ₜ inv(lkR), pub "g" ^ₜ m, I, R, XB, YA⟫) ∧
        tagA = MAC(k, ⟪pub "Init", I, R, XB, YA⟫) ∧ k.Invariant tr ∧
        ∃ (j : Nat) (ri : RuleInstance Action), tr.erase.EventLoggedAt ri j ∧ ri.actions = respActs m R I YA XB
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "KDF" [x]) ∧ derived tr.erase tid k
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A l => exact ltkOk_later hle h
    | Pk A p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, ltkOk_later hle h⟩
    | Init_1 m I R l X XB =>
      obtain ⟨hl, hX, hm, hp, lR, hXB, hlR, j, hj⟩ := h
      exact ⟨ltkOk_later hle hl, hX, ephOk_later hle hm, ephPos_later he hp, lR, hXB, ltkOk_later hle hlR, j,
        actionAt_later he hj⟩
    | Ephk s ek => obtain ⟨rfl, P, h⟩ := h; exact ⟨rfl, P, ephOk_later hle h⟩
    | Resp_1 m I R YA XB tagA k =>
      obtain ⟨lkR, lI, hl, hlI, hm, hp, hYA, hk, htag, hki, j, ri, hj, hri⟩ := h
      exact ⟨lkR, lI, ltkOk_later hle hl, ltkOk_later hle hlI, ephOk_later hle hm, ephPos_later he hp, hYA, hk,
        htag, Bytes.Invariant.mono_fast _ _ _ hle hki, j, ri, Trace.EventLoggedAt.mono ri j _ _ he hj, hri⟩
    | Sessk tid k =>
      obtain ⟨hk, hx, hd⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, derived_later he hd⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Sid s A B ms => sidOk s A B ms tr
    | .Accept s A B k => accI s A B k acts tr ∨ accR s A B k tr
    | _ => True

#tamarin_proof_trace_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages and tuples -/

theorem ek (xs : List Bytes) : app sig "KDF" xs = node "KDF" xs := app_free sig_known rfl (by decide)
theorem eM (xs : List Bytes) : app sig "MAC" xs = node "MAC" xs := app_free sig_known rfl (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e
theorem einv (x : Bytes) : inv(x) = mkInv x := by
  unfold app; simp [show sig.dh = true from rfl, Semantics.Signature.dhSyms, dhApp]
theorem mac_role : AppRoles.role "MAC" = some .mac := rfl
theorem kdf_role : AppRoles.role "KDF" = some .kdf := rfl

theorem resp_ne_init : pub "Resp" ≠ pub "Init" := fun h => by have := pub_inj h; simp at this

/-! ## Sent half-keys, and the closure of the public powers -/

theorem sid_inv {T : ProofTrace} (hinv : T.Invariant) {j : Nat} {s A B ms : Bytes}
    (h : ActionAt T.erase j (LAction.user (Action.Sid s A B ms))) : sidOk s A B ms (T.prefix j) := by
  obtain ⟨r, hr, hm⟩ := h
  exact Trace.eventInv_of_eventLoggedAt r j T hinv hr _ hm

/-- The exponent of a session with a `Sid` is the fresh value of a rule instance with actions. -/
theorem sid_pos {T : ProofTrace} (hinv : T.Invariant) {j : Nat} {s A B ms : Bytes}
    (h : ActionAt T.erase j (LAction.user (Action.Sid s A B ms))) : ephPos T.erase s := by
  obtain ⟨-, -, -, ⟨t, ht, hp⟩, -⟩ := sid_inv hinv h
  obtain ⟨r, hr, hm⟩ := h
  rcases hp with hp | ⟨ri, hri, hne⟩
  · have hlt := Trace.lt_length_of_eventLoggedAt r j _ hr
    rw [Trace.length_erase] at hlt
    rw [Trace.length_prefix] at hp
    have hj : t + 1 = j := by omega
    refine ⟨t, r, ht, by rw [hj]; exact hr, fun he => ?_⟩
    rw [he] at hm; simp at hm
  · exact ⟨t, ri, ht, Trace.EventLoggedAt.mono ri _ _ _ (prefix_erase_le T j) hri, hne⟩

/-- **A sent half-key** `X` of `s` for `P`: `g^(l*s)` for a key `l` of `P` (or, in an initiator's
    second `Sid`, a pair with it). -/
theorem sentHalf_inv {T : ProofTrace} (hinv : T.Invariant) {n : Nat} {s P X : Bytes}
    (h : sentHalf (T.prefix n).erase s P X) :
    ∃ j l, j < n ∧ ltkOk l P (T.prefix j) ∧ ephOk s P (T.prefix j) ∧ ephPos T.erase s ∧
      (X = hx2 l s ∨ ∃ YA, X = node "pair" [hx2 l s, YA]) := by
  rw [Trace.erase_prefix] at h
  obtain ⟨A, j, h | ⟨Z, h⟩⟩ := h
  · obtain ⟨hjn, h⟩ := actionAt_prefix h
    obtain ⟨l, hl, hs, -, hf⟩ := sid_inv hinv h
    refine ⟨j, l, hjn, hl, hs, sid_pos hinv h, ?_⟩
    rcases hf with hf | ⟨YA, hf⟩ | ⟨XB, hf⟩
    · exact .inl (tuple4_inj hf).2.2.2
    · exact .inr ⟨YA, tuple_fourth_pair hf⟩
    · exact absurd (tuple_third (by simp) (by simp) hf) (Ne.symm resp_ne_init)
  · obtain ⟨hjn, h⟩ := actionAt_prefix h
    obtain ⟨l, hl, hs, -, hf⟩ := sid_inv hinv h
    refine ⟨j, l, hjn, hl, hs, sid_pos hinv h, ?_⟩
    rcases hf with hf | ⟨YA, hf⟩ | ⟨XB, hf⟩
    · exact absurd (tuple_third (by simp) (by simp) hf) resp_ne_init
    · exact absurd (tuple_third (by simp) (by simp) hf) resp_ne_init
    · exact .inl (tuple5_inj hf).2.2.2.1

/-- **The public powers are closed under dropping known atoms** (D69): dropping `s` from a sent
    half-key `g^(l*s)` leaves the long-term key's `g^l`; dropping `l` (corrupt only once its agent
    `P` is revealed) leaves `g^s`, public once `P` is revealed. -/
theorem dh_drop (tr : ProofTrace) (hinv : tr.Invariant) : DHDropAt tr := by
  -- the public powers are the same for every base (the default `dhPubB`, D210)
  intro _ f f' hf hd
  have hd' : ∀ a, fw (dhFactors f') a = fw (dhFactors f) a ∨
      (fw (dhFactors f') a = 0 ∧ (a.label tr).IsCorrupt tr.erase) := fun a => by
    by_cases h : fw (dhFactors f') a = fw (dhFactors f) a
    · exact .inl h
    · exact .inr (hd a h)
  have single : ∀ x, FwEq f x → dhFactors x = [(x, 1)] → FwEq f' x ∨ ∀ a, fw (dhFactors f') a = 0 := by
    intro x hfx hx
    by_cases hxx : fw (dhFactors f') x = 0
    · right; intro a
      by_cases hax : x = a
      · subst a; exact hxx
      · rcases hd' a with h | ⟨h, -⟩
        · rw [h, hfx, fw_atomic hx, if_neg hax]
        · exact h
    · left; intro a
      rcases hd' a with h | ⟨h, -⟩
      · rw [h, hfx]
      · by_cases hax : x = a
        · subst a; exact absurd h hxx
        · rw [h, fw_atomic hx, if_neg hax]
  rcases hf with ⟨l, hfl, hl, hreg⟩ | ⟨s, P, X, x, hsh, hX, hfx⟩ | ⟨s, P, X, hsh, hs, hrev, hfs⟩
  · rcases single l hfl hl with h | h
    · exact .inr (pubPow_K h hl hreg)
    · exact .inl h
  · have hsh' : sentHalf (tr.prefix tr.length).erase s P X := by rw [Trace.prefix_length]; exact hsh
    obtain ⟨j, l, -, hlk, hse, -, hXe⟩ := sentHalf_inv hinv hsh'
    have hxm : x = mkMult [l, s] := by
      rcases hXe with h | ⟨YA, h⟩
      · rw [hX] at h; have := (node_inj h).2; simpa using this
      · rw [hX] at h; exact absurd (node_inj h).1 (by decide)
    subst hxm
    have hl := hlk.2.1
    have hs := hse.2
    have hf2 : ∀ a, fw (dhFactors f) a = (if l = a then 1 else 0) + (if s = a then 1 else 0) := fun a => by
      rw [hfx a, fw_mkMult2, fw_atomic hl, fw_atomic hs]
    have hother : ∀ a, l ≠ a → s ≠ a → fw (dhFactors f') a = 0 := fun a h1 h2 => by
      rcases hd' a with h | ⟨h, -⟩
      · rw [h, hf2, if_neg h1, if_neg h2]; rfl
      · exact h
    have hS : FwEq f' (mkMult [l, s]) → (AppPreds.dhPub f').IsCorrupt tr.erase := fun h => pubPow_S hsh hX h
    by_cases hls : l = s
    · subst s
      rcases hd' l with h | ⟨h, -⟩
      · refine .inr (hS fun a => ?_)
        by_cases hla : l = a
        · subst a; rw [h, hfx]
        · rw [hother a hla hla, ← hfx, hf2, if_neg hla]; rfl
      · left; intro a
        by_cases hla : l = a
        · subst a; exact h
        · exact hother a hla hla
    · rcases hd' l with hl' | ⟨hl', hlc⟩ <;> rcases hd' s with hs' | ⟨hs', -⟩
      · refine .inr (hS fun a => ?_)
        rw [← hfx]
        by_cases hla : l = a
        · subst a; exact hl'
        · by_cases hsa : s = a
          · subst a; exact hs'
          · rw [hother a hla hsa, hf2, if_neg hla, if_neg hsa]; rfl
      · -- `s` dropped: `g^l`, for the long-term key `l`
        refine .inr (pubPow_K (fun a => ?_) hl (regAt_later (prefix_erase_le tr j) hlk.2.2))
        rw [fw_atomic hl]
        by_cases hla : l = a
        · subst a; rw [hl', hf2]; simp [hls, Ne.symm hls]
        · by_cases hsa : s = a
          · subst a; rw [hs', if_neg hla]
          · rw [hother a hla hsa, if_neg hla]
      · -- `l` dropped: `g^s`, once `P` is revealed
        have hw := Bytes.wellFormed_of_invariant _ _ hlk.1.1
        rw [← Bytes.label.mono _ _ _ (Trace.prefix_le tr j) hw, hlk.1.2.1] at hlc
        refine .inr (pubPow_M hsh hs hlc (fun a => ?_))
        rw [fw_atomic hs]
        by_cases hsa : s = a
        · subst a; rw [hs', hf2]; simp [hls, Ne.symm hls]
        · by_cases hla : l = a
          · subst a; rw [hl', if_neg hsa]
          · rw [hother a hla hsa, if_neg hsa]
      · left; intro a
        by_cases hla : l = a
        · subst a; exact hl'
        · by_cases hsa : s = a
          · subst a; exact hs'
          · exact hother a hla hsa
  · rcases single s hfs hs with h | h
    · exact .inr (pubPow_M hsh hs hrev h)
    · exact .inl h

instance : Tamarin.DHDrop := ⟨dh_drop⟩

#tamarin_proof_attacker

/-! ## Diffie-Hellman values -/

theorem da_fresh (hbd : BytesDisjoint) {x : Bytes} (h : isFresh x = true) : dhFactors x = [(x, 1)] :=
  dhFactors_of_none (view_of_fresh hbd h)

theorem ne_one_da {x : Bytes} (hx : dhFactors x = [(x, 1)]) : x ≠ node "one" [] :=
  ne_one_of_fw (a := x) (by rw [fw_atomic hx]; simp)

theorem gx_eq (hbd : BytesDisjoint) {x : Bytes} (hx : dhFactors x = [(x, 1)]) :
    pub "g" ^ₜ x = node "exp" [pub "g", x] := by
  rw [ex]; exact mkExp_atom (hbd.app_lit _) (ne_one_da hx)

theorem gx_inj (hbd : BytesDisjoint) {a b : Bytes} (ha : dhFactors a = [(a, 1)]) (hb : dhFactors b = [(b, 1)])
    (h : pub "g" ^ₜ a = pub "g" ^ₜ b) : a = b := by
  rw [gx_eq hbd ha, gx_eq hbd hb] at h
  have := (node_inj h).2
  simpa using this

theorem mult_ne_one {p q : Bytes} (hp : dhFactors p = [(p, 1)]) (hq : dhFactors q = [(q, 1)]) :
    mkMult [p, q] ≠ node "one" [] :=
  ne_one_of_fw (a := p) (by rw [fw_mkMult2, fw_atomic hp, fw_atomic hq]; by_cases e : q = p <;> simp [e])

/-- `(g^l)^s = g^(l*s)`. -/
theorem dhe (hbd : BytesDisjoint) {l s : Bytes} (hl : dhFactors l = [(l, 1)]) (hs : dhFactors s = [(s, 1)]) :
    (pub "g" ^ₜ l) ^ₜ s = hx2 l s := by
  rw [gx_eq hbd hl, ex, mkExp_exp (ne_one_da hs) (mult_ne_one hl hs)]

/-- `g^x` is publishable once `x` is a public power. -/
theorem gpow_publishable {tr : ProofTrace} {x : Bytes} (hx : x.Invariant tr)
    (hp : (AppPreds.dhPub x).IsCorrupt tr.erase) : (node "exp" [pub "g", x]).Publishable tr :=
  ⟨exp_Invariant.2 ⟨(pub_publishable "g" tr).1, hx⟩, exp_label_pub.2 ⟨(pub_publishable "g" tr).2,
    fun trL hle _ => ⟨x, fun a ha => mem_dhAtoms_of_fw ha, .inr ((AppPreds.dhPub x).isCorrupt_mono _ _ hle hp),
      fun a _ hne => absurd rfl hne⟩⟩⟩

theorem exp_Inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (a ^ₜ b).Invariant tr := by
  rw [ex]; exact mkExp_Invariant ha hb

theorem inv_Inv {a : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) : inv(a).Invariant tr := by
  rw [einv]; exact mkInv_Invariant ha

theorem kdf_Invariant {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : KDF(x).Invariant tr := by
  rw [ek]; exact (node_Invariant_kdf kdf_role (by decide) _ _).2 (by simpa using hx)

theorem hx2_Inv {l s : Bytes} {tr : ProofTrace} (hl : l.Invariant tr) (hs : s.Invariant tr) : (hx2 l s).Invariant tr :=
  exp_Invariant.2 ⟨(pub_publishable "g" tr).1, mkMult_Invariant (by simp [hl, hs])⟩

/-! ## The rules keep the invariant -/

theorem register_ok (hbd : BytesDisjoint) :
    RuleInvF Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ hlog
  have h0 := hfr 0 (by decide)
  obtain ⟨hf, hfa⟩ := hpos 0 (by decide)
  have hw := Bytes.wellFormed_of_invariant _ _ h0.1
  rw [hfa] at hw
  have hlt := freshAt_wellFormed hw
  have hda := da_fresh hbd hf
  have hreg : regAt tr'.erase fr[0] := by
    have : tr.length - Register_pk.nFresh + 0 + 1 = tr.length := by
      have h1 : Register_pk.nFresh = 1 := rfl
      omega
    exact ⟨_, _, hfa, by rw [this]; exact hlog, by simp [mkInstance, Register_pk]⟩
  have hl : ltkOk fr[0] σ.A tr' := ⟨lift3 hle h0, hda, hreg⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hl
    · exact ⟨fr[0], rfl, hl⟩
  · intro m hm
    simp only [Register_pk, List.mem_singleton] at hm
    subst hm
    have hg := gpow_publishable hl.1.1 (pubPow_K (fun _ => rfl) hda hreg)
    rw [← gx_eq hbd hda] at hg
    exact hg⟩

theorem init1_ok (hbd : BytesDisjoint) : RuleInvF Init_1 (fun σ _ => (fun v => ephLabel v, ephUsage σ.R)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨-, -, -, hRf⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.ltkI))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R (pub "g" ^ₜ (σ.ltkR))))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨lR, hpk, hlR⟩ := h2
  have hRe : σ.ltkR = lR := gx_inj hbd (da_fresh hbd hRf) hlR.2.1 hpk
  rw [← hRe] at hlR
  obtain ⟨hf, hfa⟩ := hpos 0 (by decide)
  have hda := da_fresh hbd hf
  have he : ephOk fr[0] σ.R tr := ⟨hfr 0 (by decide), hda⟩
  have hw := Bytes.wellFormed_of_invariant _ _ he.1.1
  rw [hfa] at hw
  have hlt := freshAt_wellFormed hw
  have hn : tr.length - Init_1.nFresh + 0 + 1 = tr.length := by
    have h1 : Init_1.nFresh = 1 := rfl
    omega
  have hXB : (pub "g" ^ₜ (σ.ltkR)) ^ₜ (fr[0]) = hx2 σ.ltkR fr[0] := dhe hbd hlR.2.1 hda
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨σ.ltkR, hlR, he, ⟨_, hfa, .inl hn⟩, .inl (congrArg (fun x => ⟪σ.I, σ.R, pub "Init", x⟫) hXB)⟩
    · trivial
  intro tr' hle _ hlog
  have hsid : ActionAt tr'.erase tr.length (LAction.user (Action.Sid fr[0] σ.I σ.R
      ⟪σ.I, σ.R, pub "Init", (pub "g" ^ₜ (σ.ltkR)) ^ₜ (fr[0])⟫)) :=
    actionAt_of_loggedAt hlog (by simp only [Init_1]; exact List.mem_cons_self)
  have hpos' : ephPos tr'.erase fr[0] := ⟨_, _, hfa, by rw [hn]; exact hlog, by simp [mkInstance, Init_1]⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨ltkOk_later hle h1, rfl, ephOk_later hle he, hpos', σ.ltkR, hXB, ltkOk_later hle hlR, tr.length, hsid⟩
    · exact ⟨rfl, σ.R, ephOk_later hle he⟩
  · intro m hm
    simp only [Init_1, List.mem_singleton] at hm
    subst hm
    have hsid' := hsid
    rw [hXB] at hsid'
    have hg : (hx2 σ.ltkR fr[0]).Publishable tr' :=
      gpow_publishable (mkMult_Invariant (by simp [(ltkOk_later hle hlR).1.1, (ephOk_later hle he).1.1]))
        (pubPow_S ⟨σ.I, tr.length, .inl hsid'⟩ rfl (fun _ => rfl))
    rw [← hXB] at hg
    exact hg⟩

theorem resp1_ok (hbd : BytesDisjoint) : RuleInvF Resp_1 (fun σ _ => (fun v => ephLabel v, ephUsage σ.I)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨-, hR, -, hI, hIf⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.In σ.XB)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.ltkR))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I (pub "g" ^ₜ (σ.ltkI))))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨lI, hpk, hlI⟩ := h3
  have hIe : σ.ltkI = lI := gx_inj hbd (da_fresh hbd hIf) hlI.2.1 hpk
  rw [← hIe] at hlI
  obtain ⟨hf, hfa⟩ := hpos 0 (by decide)
  have hda := da_fresh hbd hf
  have he : ephOk fr[0] σ.I tr := ⟨hfr 0 (by decide), hda⟩
  have hw := Bytes.wellFormed_of_invariant _ _ he.1.1
  rw [hfa] at hw
  have hlt := freshAt_wellFormed hw
  have hn : tr.length - Resp_1.nFresh + 0 + 1 = tr.length := by
    have h1 : Resp_1.nFresh = 1 := rfl
    omega
  have hYA : (pub "g" ^ₜ (σ.ltkI)) ^ₜ (fr[0]) = hx2 σ.ltkI fr[0] := dhe hbd hlI.2.1 hda
  have hYAi : ((pub "g" ^ₜ (σ.ltkI)) ^ₜ (fr[0])).Invariant tr := by
    rw [hYA]; exact hx2_Inv hlI.1.1 he.1.1
  have hk : KDF(⟪(σ.XB) ^ₜ inv(σ.ltkR), pub "g" ^ₜ (fr[0]),
      σ.I, σ.R, σ.XB, (pub "g" ^ₜ (σ.ltkI)) ^ₜ (fr[0])⟫).Invariant tr :=
    kdf_Invariant (tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨exp_Inv h1.1 (inv_Inv h2.1.1), exp_Inv (pub_publishable "g" tr).1 he.1.1, (isPub_publishable hI tr).1,
        (isPub_publishable hR tr).1, h1.1, hYAi⟩))
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨σ.ltkI, hlI, he, ⟨_, hfa, .inl hn⟩,
        .inr (.inr ⟨σ.XB, congrArg (fun x => ⟪σ.R, σ.I, pub "Resp", x, σ.XB⟫) hYA⟩)⟩
    · trivial
    · trivial
  intro tr' hle _ hlog
  have hsid : ActionAt tr'.erase tr.length (LAction.user (Action.Sid fr[0] σ.R σ.I
      ⟪σ.R, σ.I, pub "Resp", (pub "g" ^ₜ (σ.ltkI)) ^ₜ (fr[0]), σ.XB⟫)) :=
    actionAt_of_loggedAt hlog (by simp only [Resp_1]; exact List.mem_cons_self)
  have hpos' : ephPos tr'.erase fr[0] := ⟨_, _, hfa, by rw [hn]; exact hlog, by simp [mkInstance, Resp_1]⟩
  have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨σ.ltkR, σ.ltkI, ltkOk_later hle h2, ltkOk_later hle hlI, ephOk_later hle he, hpos', hYA, rfl, rfl, hk',
        tr.length, _, hlog, by simp [Resp_1, mkInstance, respActs]⟩
    · exact ⟨rfl, σ.I, ephOk_later hle he⟩
  · intro m hm
    simp only [Resp_1, List.mem_singleton] at hm
    subst hm
    have hsid' := hsid
    rw [hYA] at hsid'
    have hYAp : ((pub "g" ^ₜ (σ.ltkI)) ^ₜ (fr[0])).Publishable tr' := by
      rw [hYA]
      exact gpow_publishable (mkMult_Invariant (by simp [(ltkOk_later hle hlI).1.1, (ephOk_later hle he).1.1]))
        (pubPow_S ⟨σ.R, tr.length, .inr ⟨σ.XB, hsid'⟩⟩ rfl (fun _ => rfl))
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hYAp, ?_⟩
    (try dsimp only [Resp_1.X, Resp_1.Y, Resp_1.YA, Resp_1.key, Resp_1.m2, Resp_1.pkI, Resp_1.tagA, Resp_1.tagB]; rw [eM])
    have hmsg : ⟪pub "Resp", σ.R, σ.I, (pub "g" ^ₜ (σ.ltkI)) ^ₜ (fr[0]), σ.XB⟫.Invariant
        tr' :=
      tuple_Invariant sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(pub_publishable _ tr').1, (isPub_publishable hR tr').1, (isPub_publishable hI tr').1, hYAp.1,
          Bytes.Invariant.mono_fast _ _ _ hle h1.1⟩)
    exact mac_publishable mac_role (by decide) hk' hmsg (.inl (.inl ⟨fr[0], σ.R, σ.I, _, σ.XB, tr.length, rfl, hsid⟩))⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hI, hR, -, -, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.m1 σ.I σ.R σ.ltkI σ.X σ.XB))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hl, hX, hm, hpos, lR, hXB, hlR, j0, hj0⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.YA, app sig "MAC"
      [KDF(⟪σ.X, (σ.YA) ^ₜ inv(σ.ltkI), σ.I, σ.R, σ.XB, σ.YA⟫),
        ⟪pub "Resp", σ.R, σ.I, σ.YA, σ.XB⟫]⟫)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h2
  have hYA := tuple_args_publishable sig_known rfl h2 (by simp) σ.YA (by simp)
  have hmac := tuple_args_publishable sig_known rfl h2 (by simp) _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  rw [eM] at hmac
  have hmac' := mac_inv mac_role (by decide) hmac
  have hj0' := hj0
  rw [hXB] at hj0'
  have hXBp : σ.XB.Publishable tr := by
    rw [hXB]
    exact gpow_publishable (mkMult_Invariant (by simp [hlR.1.1, hm.1.1]))
      (pubPow_S ⟨σ.I, j0, .inl hj0'⟩ rfl (fun _ => rfl))
  have hk : KDF(⟪σ.X, (σ.YA) ^ₜ inv(σ.ltkI), σ.I, σ.R, σ.XB, σ.YA⟫).Invariant
      tr :=
    kdf_Invariant (tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by rw [hX]; exact exp_Inv (pub_publishable "g" tr).1 hm.1.1, exp_Inv hYA.1 (inv_Inv hl.1.1),
        (isPub_publishable hI tr).1, (isPub_publishable hR tr).1, hXBp.1, hYA.1⟩))
  have hacc : accI σ.m1 σ.I σ.R
      KDF(⟪σ.X, (σ.YA) ^ₜ inv(σ.ltkI), σ.I, σ.R, σ.XB, σ.YA⟫)
      ((Init_2.actions σ fr).map LAction.user) tr :=
    ⟨hk, σ.X, σ.XB, σ.YA, σ.ltkI, lR, hX, hXB, rfl, hm, hpos, hl, hlR, by simp [Init_2], ⟨j0, hj0⟩, hmac'⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · obtain ⟨t, ri, ht, hri, hne⟩ := hpos
      exact ⟨lR, hlR, hm, ⟨t, ht, .inr ⟨ri, hri, hne⟩⟩, .inr (.inl ⟨σ.YA, by rw [hXB]⟩)⟩
    · trivial
    · exact .inl hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.Accept σ.m1 σ.I σ.R
    KDF(⟪σ.X, (σ.YA) ^ₜ inv(σ.ltkI), σ.I, σ.R, σ.XB, σ.YA⟫))
    (by simp [Init_2])
  have hk' := Bytes.Invariant.mono_fast _ _ _ hle hk
  have he := Trace.erase.mono tr tr' hle
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_2, List.mem_singleton] at hc
    subst hc
    exact ⟨hk', ⟨_, ek _⟩, j, σ.I, σ.R, hj⟩
  · intro m hm2
    simp only [Init_2, List.mem_singleton] at hm2
    subst hm2
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have hYA' := Bytes.Publishable.mono_fast _ _ _ hle hYA
    have hXB' := Bytes.Publishable.mono_fast _ _ _ hle hXBp
    refine ⟨hYA', hXB', ?_⟩
    (try dsimp only [Init_2.Y, Init_2.key, Init_2.tagA, Init_2.tagB]; rw [eM])
    have hmsg : ⟪pub "Init", σ.I, σ.R, σ.XB, σ.YA⟫.Invariant tr' :=
      tuple_Invariant sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(pub_publishable _ tr').1, (isPub_publishable hI tr').1, (isPub_publishable hR tr').1, hXB'.1, hYA'.1⟩)
    exact mac_publishable mac_role (by decide) hk' hmsg
      (.inl (.inr ⟨σ.m1, σ.I, σ.R, σ.XB, σ.YA, j0, rfl, actionAt_later he hj0⟩))⟩

theorem resp2_ok : RuleInv Resp_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Resp_1 σ.m2 σ.I σ.R σ.YA σ.XB σ.tagA σ.key))) (by simp [Resp_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨lkR, lI, hl, hlI, hm, hpos, hYA, hk, htag, hki, jR, riR, hjR, hriR⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.YA, σ.XB, σ.tagA⟫)) (by simp [Resp_2])
  simp only [Prem.fact, stateInv_In] at h2
  have htp := tuple_args_publishable sig_known rfl h2 (by simp) σ.tagA (by simp)
  rw [htag, eM] at htp
  have hmac' := mac_inv mac_role (by decide) htp
  have hacc : accR σ.m2 σ.R σ.I σ.key tr :=
    ⟨hki, σ.XB, σ.YA, lkR, lI, hYA, hk, hm, hpos, hl, hlI, ⟨jR, riR, hjR, hriR⟩, hmac'⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_2, List.mem_singleton] at ha
    subst ha
    exact .inr hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.Accept σ.m2 σ.R σ.I σ.key) (by simp [Resp_2])
  refine ⟨?_, by simp [Resp_2]⟩
  intro c hc
  simp only [Resp_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hki, ⟨_, hk.trans (ek _)⟩, j, σ.R, σ.I, hj⟩⟩

theorem sessk_ok : RuleInv Sessk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sessk σ.tid σ.k))) (by simp [Sessk_reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨x, hkx⟩, hd⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Sessk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Sessk_reveal], ?_⟩
  intro m hm
  simp only [Sessk_reveal, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.SesskRev σ.tid) (by simp [Sessk_reveal])
  have he := Trace.erase.mono tr tr' hle
  rw [hkx, node_label_kdf kdf_role (by decide)]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  left
  show (revLabel (node "KDF" [x])).IsCorrupt trL
  rw [← hkx]
  exact ⟨σ.tid, i, actionAt_later hleL hi, derived_later hleL (derived_later he hd)⟩⟩

theorem ltk_ok : RuleInv Ltk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Ltk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.lkA))) (by simp [Ltk_reveal])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨⟨hl, hlab, -⟩, -, -⟩ := hp
  refine ⟨by simp [Ltk_reveal], ?_⟩
  intro m hm
  simp only [Ltk_reveal, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkRev σ.A) (by simp [Ltk_reveal])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem ephk_ok : RuleInv Ephk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Ephk σ.s σ.ek))) (by simp [Ephk_reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hse, P, ⟨hl, hlab, -⟩, -⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Ephk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Ephk_reveal], ?_⟩
  intro m hm
  simp only [Ephk_reveal, List.mem_singleton] at hm
  subst hm
  rw [hse]
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.EphkRev σ.s) (by simp [Ephk_reveal])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok hbd⟩
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, resp1_ok hbd⟩
  · exact ⟨_, (init2_ok hbd).toF⟩
  · exact ⟨_, resp2_ok.toF⟩
  · exact ⟨_, sessk_ok.toF⟩
  · exact ⟨_, ltk_ok.toF⟩
  · exact ⟨_, ephk_ok.toF⟩

/-! ## The lemma -/

/-- A component of a known key, corrupt with its label on the whole trace. -/
theorem comp_corrupt {trP : ProofTrace} {k : Nat} {xs : List Bytes}
    (h2 : (node "KDF" [tuple sig xs]).Invariant (trP.prefix k))
    (hc : ((tuple sig xs).label (trP.prefix k)).IsCorrupt trP.erase) (d : Bytes) (hd : d ∈ xs) :
    (d.label trP).IsCorrupt trP.erase := by
  have h := tuple_corrupt sig_known rfl hc d hd
  have hi := tuple_args_Invariant sig_known rfl (((node_Invariant_kdf kdf_role (by decide) _ _).1 h2) _
    (List.mem_singleton.2 rfl)) d hd
  rwa [label_trP (Bytes.wellFormed_of_invariant _ _ hi)] at h

theorem ltk_rev {T : ProofTrace} {j : Nat} {l A : Bytes} {E : ExecTrace} (hl : ltkOk l A (T.prefix j))
    (h : (l.label T).IsCorrupt E) : ∃ i, ActionAt E i (LAction.user (Action.LtkRev A)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ hl.1.1), hl.1.2.1] at h; exact h

theorem eph_rev {T : ProofTrace} {j : Nat} {s P : Bytes} {E : ExecTrace} (hs : ephOk s P (T.prefix j))
    (h : (s.label T).IsCorrupt E) : ∃ i, ActionAt E i (LAction.user (Action.EphkRev s)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ hs.1.1), hs.1.2.1] at h; exact h

/-- The usage of a value that is not known by a prefix: the one it was generated with. -/
theorem usage_exact {T : ProofTrace} {j n : Nat} (hjn : j ≤ n) {x : Bytes} {L : Label} {u : Usage}
    (h : x.Invariant (T.prefix j) ∧ x.label (T.prefix j) = L ∧ x.HasUsage u (T.prefix j))
    (hnc : ¬ (x.label T).IsCorrupt (T.prefix n).erase) : x.usage T = u := by
  have hw := Bytes.wellFormed_of_invariant _ _ h.1
  rcases h.2.2 with hu | hf
  · rw [← Bytes.usage.mono _ _ _ (Trace.prefix_le T j) hw]; exact hu
  · exfalso
    apply hnc
    rw [← label_trP hw]
    exact hf _ (Trace.erase.mono _ _ (Trace.prefix.mono_index T j n hjn)) (Label.isCorrupt_pub _)

/-- **The peer of a session's exponent** is unique while the exponent is not revealed. -/
theorem eph_peer {T : ProofTrace} {n j1 j2 : Nat} (h1 : j1 ≤ n) (h2 : j2 ≤ n) {m P P' : Bytes}
    (hm : ephOk m P (T.prefix j1)) (hm' : ephOk m P' (T.prefix j2))
    (hnc : ¬ (m.label T).IsCorrupt (T.prefix n).erase) : P = P' := by
  have u1 := usage_exact h1 hm.1 hnc
  have u2 := usage_exact h2 hm'.1 hnc
  rw [u1] at u2
  simpa [ephUsage] using u2

/-- A long-term key is not a session's exponent (D62: their instances differ). -/
theorem reg_ne_pos {E : ExecTrace} {l : Bytes} (hr : regAt E l) (hp : ephPos E l) : False := by
  obtain ⟨t, ri, rfl, h1, h2⟩ := hr
  obtain ⟨t', ri', he, h1', h2'⟩ := hp
  obtain rfl := freshAt_inj he
  obtain rfl := eventLoggedAt_unique h1 h1'
  exact h2' h2

/-- **The public powers on a prefix**: a long-term key, a sent half-key `l*s` (a key `l` and an
    exponent `s` for the same peer), or an exponent `s` whose peer is revealed. -/
theorem pubPow_cases {T : ProofTrace} (hinv : T.Invariant) {n : Nat} {f : Bytes}
    (hp : (AppPreds.dhPub f).IsCorrupt (T.prefix n).erase) :
    (∃ l, FwEq f l ∧ dhFactors l = [(l, 1)] ∧ regAt T.erase l) ∨
    (∃ l s P j, j < n ∧ (∀ a, fw (dhFactors f) a = fw (dhFactors l) a + fw (dhFactors s) a) ∧
      ltkOk l P (T.prefix j) ∧ ephOk s P (T.prefix j)) ∨
    (∃ s P j, j < n ∧ FwEq f s ∧ ephOk s P (T.prefix j) ∧
      ∃ i, ActionAt (T.prefix n).erase i (LAction.user (Action.LtkRev P))) := by
  rcases hp with ⟨l, h1, h2, h3⟩ | ⟨s, P, X, x, hsh, hX, hfx⟩ | ⟨s, P, X, hsh, -, hrev, hfs⟩
  · exact .inl ⟨l, h1, h2, regAt_later (prefix_erase_le T n) h3⟩
  · obtain ⟨j, l, hjn, hlk, hse, -, hXe⟩ := sentHalf_inv hinv hsh
    have hxm : x = mkMult [l, s] := by
      rcases hXe with h | ⟨YA, h⟩
      · rw [hX] at h; have := (node_inj h).2; simpa using this
      · rw [hX] at h; exact absurd (node_inj h).1 (by decide)
    subst hxm
    exact .inr (.inl ⟨l, s, P, j, hjn, fun a => by rw [hfx a, fw_mkMult2], hlk, hse⟩)
  · obtain ⟨j, -, hjn, -, hse, -, -⟩ := sentHalf_inv hinv hsh
    exact .inr (.inr ⟨s, P, j, hjn, hfs, hse, hrev⟩)

/-- The public powers have no negative exponents. -/
theorem pubPow_nonneg {T : ProofTrace} (hinv : T.Invariant) {n : Nat} {f : Bytes}
    (hp : (AppPreds.dhPub f).IsCorrupt (T.prefix n).erase) (a : Bytes) : 0 ≤ fw (dhFactors f) a := by
  rcases pubPow_cases hinv hp with ⟨l, h1, h2, -⟩ | ⟨l, s, P, j, -, h1, hl, hs⟩ | ⟨s, P, j, -, h1, hs, -⟩
  · rw [h1, fw_atomic h2]; split <;> decide
  · rw [h1, fw_atomic hl.2.1, fw_atomic hs.2]; split <;> split <;> decide
  · rw [h1, fw_atomic hs.2]; split <;> decide

/-- **A corrupt power `g^e` with `e = m*l'/l`** (`l = l'` allowed), for the exponent `m` of a
    session for `P` and keys `l`, `l'` of `P`: `m` or a key of `P` is revealed. -/
theorem half_rev {T : ProofTrace} (hinv : T.Invariant) {n jm jl jl' : Nat} (hjm : jm ≤ n)
    {e m l l' P : Bytes} (hm : ephOk m P (T.prefix jm)) (hmp : ephPos T.erase m)
    (hl : ltkOk l P (T.prefix jl)) (hl' : ltkOk l' P (T.prefix jl'))
    (hfw : ∀ a, fw (dhFactors e) a = (if m = a then 1 else 0) + (if l' = a then 1 else 0) - (if l = a then 1 else 0))
    (h : (Label.dhPart (·.label T) e).IsCorrupt (T.prefix n).erase) :
    (∃ i, ActionAt (T.prefix n).erase i (LAction.user (Action.EphkRev m))) ∨
      ∃ i, ActionAt (T.prefix n).erase i (LAction.user (Action.LtkRev P)) := by
  by_cases hem : ∃ i, ActionAt (T.prefix n).erase i (LAction.user (Action.EphkRev m))
  · exact .inl hem
  by_cases hlp : ∃ i, ActionAt (T.prefix n).erase i (LAction.user (Action.LtkRev P))
  · exact .inr hlp
  exfalso
  have hmc : ¬ (m.label T).IsCorrupt (T.prefix n).erase := fun hc => hem (eph_rev hm hc)
  have hkc : ∀ {k : Bytes} {j : Nat}, ltkOk k P (T.prefix j) → ¬ (k.label T).IsCorrupt (T.prefix n).erase :=
    fun hk hc => hlp (ltk_rev hk hc)
  have hlm : l ≠ m := fun he => reg_ne_pos (regAt_later (prefix_erase_le T jl) hl.2.2) (he ▸ hmp)
  have hl'm : l' ≠ m := fun he => reg_ne_pos (regAt_later (prefix_erase_le T jl') hl'.2.2) (he ▸ hmp)
  obtain ⟨f, hfs, hfp, hfr⟩ := h
  -- `f` agrees with `e` on the atoms that are not corrupt
  have hagree : ∀ a, ¬ (a.label T).IsCorrupt (T.prefix n).erase → fw (dhFactors e) a ≠ 0 →
      fw (dhFactors f) a = fw (dhFactors e) a := fun a hnc hne =>
    Classical.byContradiction fun hd => hnc (hfr a (mem_dhAtoms_of_fw hne) (Ne.symm hd))
  have hem1 : fw (dhFactors e) m = 1 := by rw [hfw]; simp [hlm, hl'm]
  have hfm : fw (dhFactors f) m = 1 := (hagree m hmc (by rw [hem1]; decide)).trans hem1
  rcases hfp with hz | hp
  · rw [hz m] at hfm; exact absurd hfm (by decide)
  by_cases hll : l = l'
  · subst l'
    rcases pubPow_cases hinv hp with ⟨l0, hfl0, hl0, hreg⟩ | ⟨l0, s0, P0, j0, hj0, hf2, hl0k, hs0e⟩ |
        ⟨s0, P0, j0, hj0, hfs0, hs0e, hrev⟩
    · -- `g^l0` for a long-term key: `l0 = m`, which is an exponent
      rw [hfl0, fw_atomic hl0] at hfm
      by_cases he : l0 = m
      · subst he; exact reg_ne_pos hreg hmp
      · rw [if_neg he] at hfm; exact absurd hfm (by decide)
    · -- a sent half-key `g^(l0*s0)`: `s0 = m`, and `l0` is a known key of `P`
      have hl0m : l0 ≠ m := fun he => reg_ne_pos (regAt_later (prefix_erase_le T j0) hl0k.2.2) (he ▸ hmp)
      have hs0m : s0 = m := by
        rw [hf2, fw_atomic hl0k.2.1, fw_atomic hs0e.2, if_neg hl0m] at hfm
        by_cases hs : s0 = m
        · exact hs
        · rw [if_neg hs] at hfm; exact absurd hfm (by decide)
      subst hs0m
      obtain rfl : P = P0 := eph_peer hjm (Nat.le_of_lt hj0) hm hs0e hmc
      have hfl0 : fw (dhFactors f) l0 = 1 := by
        rw [hf2, fw_atomic hl0k.2.1, fw_atomic hs0e.2]; simp [hl0m, Ne.symm hl0m]
      have hel0 : fw (dhFactors e) l0 = 0 := by rw [hfw]; simp [hl0m, Ne.symm hl0m]
      exact hkc hl0k (hfr l0 (hfs l0 (by rw [hfl0]; decide)) (by rw [hel0, hfl0]; decide))
    · -- `g^s0` with its peer revealed: `s0 = m`, so the peer is `P`
      rw [hfs0, fw_atomic hs0e.2] at hfm
      have hs0m : s0 = m := by
        by_cases hs : s0 = m
        · exact hs
        · rw [if_neg hs] at hfm; exact absurd hfm (by decide)
      subst hs0m
      obtain rfl : P = P0 := eph_peer hjm (Nat.le_of_lt hj0) hm hs0e hmc
      exact hlp hrev
  · -- `l ≠ l'`: the exponent of `l` is `-1`, which no public power has
    have hel : fw (dhFactors e) l = -1 := by rw [hfw]; simp [hlm, Ne.symm hlm, hll, Ne.symm hll]
    have hfl := hagree l (hkc hl) (by rw [hel]; decide)
    have hnn := pubPow_nonneg hinv hp l
    rw [hfl, hel] at hnn
    exact absurd hnn (by decide)

/-- A corrupt `g^s`: its exponent's part. -/
theorem gx_part {T : ProofTrace} {E : ExecTrace} {s : Bytes} (hs : dhFactors s = [(s, 1)])
    (h : ((pub "g" ^ₜ s).label T).IsCorrupt E) : (Label.dhPart (·.label T) s).IsCorrupt E := by
  rw [gx_eq bytes_disjoint hs] at h; exact (exp_corrupt_iff.1 h).2

/-- `(g^(l'*m))^inv(l) = g^(l'*m/l)`. -/
theorem half_eq {l l' m : Bytes} (hl : dhFactors l = [(l, 1)]) (hl' : dhFactors l' = [(l', 1)])
    (hm : dhFactors m = [(m, 1)]) (hlm : l ≠ m) (hl'm : l' ≠ m) :
    hx2 l' m ^ₜ inv(l) = node "exp" [pub "g", mkMult [mkMult [l', m], mkInv l]] := by
  rw [ex, einv, mkExp_exp (ne_one_of_fw (a := l) (by rw [fw_mkInv, fw_atomic hl]; simp))
    (ne_one_of_fw (a := m) (by
      rw [fw_mkMult2, fw_mkMult2, fw_mkInv, fw_atomic hl, fw_atomic hl', fw_atomic hm]; simp [hlm, hl'm]))]

theorem fw_half {l l' m : Bytes} (hl : dhFactors l = [(l, 1)]) (hl' : dhFactors l' = [(l', 1)])
    (hm : dhFactors m = [(m, 1)]) (a : Bytes) :
    fw (dhFactors (mkMult [mkMult [l', m], mkInv l])) a =
      (if m = a then 1 else 0) + (if l' = a then 1 else 0) - (if l = a then 1 else 0) := by
  rw [fw_mkMult2, fw_mkMult2, fw_mkInv, fw_atomic hl, fw_atomic hl', fw_atomic hm]
  by_cases h1 : m = a <;> by_cases h2 : l' = a <;> by_cases h3 : l = a <;> simp [h1, h2, h3]

/-- **A corrupt inverse power `b^inv(l)`** needs `l`: no public power has a negative exponent. -/
theorem inv_rev {T : ProofTrace} (hinv : T.Invariant) {n : Nat} {l : Bytes} (hl : dhFactors l = [(l, 1)])
    (h : (Label.dhPart (·.label T) (mkInv l)).IsCorrupt (T.prefix n).erase) :
    (l.label T).IsCorrupt (T.prefix n).erase := by
  obtain ⟨f, -, hfp, hfr⟩ := h
  have he : fw (dhFactors (mkInv l)) l = -1 := by rw [fw_mkInv, fw_atomic hl]; simp
  by_cases hc : (l.label T).IsCorrupt (T.prefix n).erase
  · exact hc
  have hfl : fw (dhFactors f) l = -1 := by
    by_cases hd : fw (dhFactors (mkInv l)) l = fw (dhFactors f) l
    · rw [← hd, he]
    · exact absurd (hfr l (mem_dhAtoms_of_fw (by rw [he]; decide)) hd) hc
  rcases hfp with hz | hp
  · rw [hz l] at hfl; exact absurd hfl (by decide)
  · have := pubPow_nonneg hinv hp l
    rw [hfl] at this
    exact absurd this (by decide)

/-- The two halves of a key: if both are known, the lemma's conditions on a matching session
    `ss` are violated. -/
theorem combo {E : ExecTrace} {s ss A B : Bytes}
    (h1 : (∃ i, ActionAt E i (LAction.user (Action.EphkRev s))) ∨ ∃ i, ActionAt E i (LAction.user (Action.LtkRev B)))
    (h2 : (∃ i, ActionAt E i (LAction.user (Action.EphkRev ss))) ∨ ∃ i, ActionAt E i (LAction.user (Action.LtkRev A)))
    (hAs : ¬∃ i6 i7, ActionAt E i6 (LAction.user (Action.LtkRev A)) ∧ ActionAt E i7 (LAction.user (Action.EphkRev s)))
    (hBss : ¬∃ i6 i7, ActionAt E i6 (LAction.user (Action.LtkRev B)) ∧ ActionAt E i7 (LAction.user (Action.EphkRev ss)))
    (hAB : ¬∃ i6 i7, ActionAt E i6 (LAction.user (Action.LtkRev A)) ∧ ActionAt E i7 (LAction.user (Action.LtkRev B)))
    (hss : ¬∃ i6 i7, ActionAt E i6 (LAction.user (Action.EphkRev s)) ∧ ActionAt E i7 (LAction.user (Action.EphkRev ss))) :
    False := by
  rcases h1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases h2 with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact hss ⟨a, b, ha, hb⟩
  · exact hAs ⟨b, a, hb, ha⟩
  · exact hBss ⟨a, b, ha, hb⟩
  · exact hAB ⟨b, a, hb, ha⟩

/-- A revealed session with the test initiator's key: the test session, or a responder whose
    `Sid` matches the test's `Match`. -/
theorem rev_init {trP : ProofTrace} (hinv : trP.Invariant) {tid s A B Y XB YA : Bytes}
    (hs : dhFactors s = [(s, 1)])
    (hd : derived trP.erase tid (node "KDF" [⟪pub "g" ^ₜ s, Y, A, B, XB, YA⟫])) :
    tid = s ∨ ∃ j, ActionAt trP.erase j (LAction.user (Action.Sid tid B A ⟪B, A, pub "Resp", YA, XB⟫)) := by
  obtain ⟨j, A', B', rj, hrj, hmj⟩ := hd
  have hev : accI tid A' B' _ rj.actions (trP.prefix j) ∨ accR tid A' B' _ (trP.prefix j) :=
    Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
  rcases hev with ⟨-, X', XB', YA', lkI', lR', hX', -, hke, he', -⟩ |
    ⟨-, XB', YA', lkR', lI', -, hke, -, -, -, -, ⟨jR, riR, hjR, hriR⟩, -⟩
  · rw [ek] at hke
    have h' := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at h'
    have h1 := (tuple6_inj h').1
    rw [hX'] at h1
    exact .inl (gx_inj bytes_disjoint he'.2 hs h1.symm)
  · rw [ek] at hke
    have h' := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at h'
    obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := tuple6_inj h'
    refine .inr ⟨jR, riR, Trace.EventLoggedAt.mono riR jR _ _ (prefix_erase_le trP j) hjR, ?_⟩
    rw [hriR]; simp [respActs]

/-- A revealed session with the test responder's key: the test session, or an initiator whose
    first `Sid` matches the test's `Match`. -/
theorem rev_resp {trP : ProofTrace} (hinv : trP.Invariant) {tid s A B X XB YA : Bytes}
    (hs : dhFactors s = [(s, 1)])
    (hd : derived trP.erase tid (node "KDF" [⟪X, pub "g" ^ₜ s, B, A, XB, YA⟫])) :
    tid = s ∨ ∃ j, ActionAt trP.erase j (LAction.user (Action.Sid tid B A ⟪B, A, pub "Init", XB⟫)) := by
  obtain ⟨j, A', B', rj, hrj, hmj⟩ := hd
  have hev : accI tid A' B' _ rj.actions (trP.prefix j) ∨ accR tid A' B' _ (trP.prefix j) :=
    Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
  rcases hev with ⟨-, X', XB', YA', lkI', lR', -, -, hke, -, -, -, -, -, ⟨j0, hj0⟩, -⟩ |
    ⟨-, XB', YA', lkR', lI', -, hke, he', -⟩
  · rw [ek] at hke
    have h' := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at h'
    obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := tuple6_inj h'
    exact .inr ⟨j0, actionAt_later (prefix_erase_le trP j) hj0⟩
  · rw [ek] at hke
    have h' := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at h'
    have h2 := (tuple6_inj h').2.1
    exact .inl (gx_inj bytes_disjoint he'.2 hs h2.symm)

/-- **`KAS_key_secrecy`**, proven with Bob DyLean's methodology, without hypotheses (D69, D70). -/
theorem KAS_key_secrecy_proof : KAS_key_secrecy := by
  intro tr h hlin _ ⟨i1, i2, s, A, B, k, hi, hK, hns, hmatch, hnomatch⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok bytes_disjoint) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI s A B k ri.actions (trP.prefix i1) ∨ accR s A B k (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  have hpi := prefix_erase_le trP i1
  have hi1 : i1 ≤ trP.length := actionAt_le_length (a := LAction.user (Action.Accept s A B k)) ⟨ri, hri, hmem⟩
  have hfull : trP.erase = (trP.prefix trP.length).erase := by rw [Trace.prefix_length]
  rcases hev with ⟨-, X, XB, YA, lkI, lR, hX, hXB, hke, hm, hpos, hl, hlR, hacts, -, hmac⟩ |
    ⟨-, XB, YA, lkR, lI, hYA, hke, hm, hpos, hl, hlI, ⟨jR, riR, hjR, hriR⟩, hmac⟩
  · -- the test session is an initiator: its `Match` is in its own instance
    subst hX hXB
    have hmp := ephPos_later hpi hpos
    have hM : ActionAt trP.erase i1 (LAction.user (Action.Match s ⟪B, A, pub "Resp", YA, hx2 lR s⟫)) :=
      ⟨ri, hri, by rw [hacts]; simp⟩
    have hown : (∃ ss i4 i5 C D ms, ActionAt trP.erase i4 (LAction.user (Action.Sid ss C D ms)) ∧
        ActionAt trP.erase i5 (LAction.user (Action.Match s ms))) →
        ∃ ss j, ActionAt trP.erase j (LAction.user (Action.Sid ss B A ⟪B, A, pub "Resp", YA, hx2 lR s⟫)) := by
      rintro ⟨ss, i4, i5, C, D, ms, h4, h5⟩
      obtain rfl := match_same_event trace_disjoint h hlin h5 hM
      obtain ⟨ri5, hri5, hm5⟩ := h5
      obtain rfl := eventLoggedAt_unique hri5 hri
      rw [hacts] at hm5
      simp only [List.mem_cons, List.not_mem_nil, or_false, LAction.user.injEq, reduceCtorEq, false_or,
        Action.Match.injEq, true_and] at hm5
      subst hm5
      obtain ⟨l, -, -, -, hf⟩ := sid_inv hinv h4
      rcases hf with hf | ⟨YA', hf⟩ | ⟨XB', hf⟩
      · exact absurd (tuple_third (by simp) (by simp) hf) resp_ne_init
      · exact absurd (tuple_third (by simp) (by simp) hf) resp_ne_init
      · obtain ⟨rfl, rfl, -, -, -⟩ := tuple5_inj hf
        exact ⟨ss, i4, h4⟩
    by_cases hex : ∃ ss j, ActionAt trP.erase j
        (LAction.user (Action.Sid ss B A ⟪B, A, pub "Resp", YA, hx2 lR s⟫))
    · -- a matching responder `ss`: the other half is `YA^inv(lkI)` with `ss`'s `YA`
      obtain ⟨ss, j, hj⟩ := hex
      obtain ⟨-, hAs, hBss, hAB, hsss⟩ := hmatch ss j i1 B A _ ⟨hj, hM⟩
      obtain ⟨l', hl'k, hsse, -, hf⟩ := sid_inv hinv hj
      have hYA : YA = hx2 l' ss := by
        rcases hf with hf | ⟨YA', hf⟩ | ⟨XB', hf⟩
        · exact absurd (tuple_third (by simp) (by simp) hf) resp_ne_init
        · exact absurd (tuple_third (by simp) (by simp) hf) resp_ne_init
        · exact (tuple5_inj hf).2.2.2.1
      subst hYA
      have hssp := sid_pos hinv hj
      have hj' := actionAt_le_length hj
      obtain ⟨hk2, hkc⟩ := known_corrupt hinv hK
      rw [hke, ek] at hkc hk2
      rcases kdf_corrupt kdf_role (by decide) hkc with ⟨tid, i, hi', hd⟩ | hargs
      · rcases rev_init hinv hm.2 hd with rfl | ⟨j', hj''⟩
        · exact hns ⟨i, hi'⟩
        · exact (hmatch tid j' i1 B A _ ⟨hj'', hM⟩).1 ⟨i, hi'⟩
      · have ht := hargs _ (List.mem_singleton.2 rfl)
        have h1 := comp_corrupt hk2 ht (pub "g" ^ₜ s) (by simp)
        have h2 := comp_corrupt hk2 ht (hx2 l' ss ^ₜ inv(lkI)) (by simp)
        refine combo ?_ ?_ hAs hBss hAB hsss
        · have hp := gx_part hm.2 h1
          rw [hfull] at hp ⊢
          exact half_rev hinv hi1 hm hmp hlR hlR (fun a => by rw [fw_atomic hm.2]; simp) hp
        · have hlI : lkI ≠ ss := fun he => reg_ne_pos (regAt_later (prefix_erase_le trP i1) hl.2.2) (he ▸ hssp)
          have hl'I : l' ≠ ss := fun he => reg_ne_pos (regAt_later (prefix_erase_le trP j) hl'k.2.2) (he ▸ hssp)
          rw [half_eq hl.2.1 hl'k.2.1 hsse.2 hlI hl'I] at h2
          have hp := (exp_corrupt_iff.1 h2).2
          rw [hfull] at hp ⊢
          exact half_rev hinv hj' hsse hssp hl hl'k (fw_half hl.2.1 hl'k.2.1 hsse.2) hp
    · -- no matching session: the test's MAC was made under a key corrupt at its acceptance
      have hnex := fun hm' => hex (hown hm')
      obtain ⟨hnE, hnB⟩ := hnomatch hnex
      rcases hmac with (⟨ss, R', I', YA', XB', j, hmsg, hj⟩ | ⟨ss, I', R', XB', YA', j, hmsg, -⟩) | hkp
      · obtain ⟨-, rfl, rfl, rfl, rfl⟩ := tuple5_inj hmsg
        exact hex ⟨ss, j, actionAt_later hpi hj⟩
      · exact resp_ne_init (tuple5_inj hmsg).1
      · have hc : (k.label (trP.prefix i1)).IsCorrupt (trP.prefix i1).erase := corrupt_of_canFlow hkp.2
        rw [hke, ek] at hc
        rcases kdf_corrupt kdf_role (by decide) hc with ⟨tid, i, hi', hd⟩ | hargs
        · rcases rev_init hinv hm.2 (derived_later hpi hd) with rfl | ⟨j', hj'⟩
          · exact hns ⟨i, actionAt_later hpi hi'⟩
          · exact hex ⟨tid, j', hj'⟩
        · have hs := tuple_corrupt sig_known rfl (hargs _ (List.mem_singleton.2 rfl))
            (pub "g" ^ₜ s) (by simp)
          have hsi : (pub "g" ^ₜ s).Invariant (trP.prefix i1) := exp_Inv (pub_publishable "g" _).1 hm.1.1
          rw [label_trP (Bytes.wellFormed_of_invariant _ _ hsi)] at hs
          rcases half_rev hinv (Nat.le_refl i1) hm hmp hlR hlR (fun a => by rw [fw_atomic hm.2]; simp)
            (gx_part hm.2 hs) with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact hnE ⟨r, actionAt_later hpi hr⟩
          · rw [Trace.erase_prefix] at hr
            obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
            exact hnB ⟨r, hr', hlt⟩
  · -- the test session is a responder: its `Match` is in its `Resp_1` instance
    subst hYA
    have hmp := ephPos_later hpi hpos
    have hjR' := Trace.EventLoggedAt.mono riR jR _ _ hpi hjR
    have hM : ActionAt trP.erase jR (LAction.user (Action.Match s ⟪B, A, pub "Init", XB⟫)) :=
      ⟨riR, hjR', by rw [hriR]; simp [respActs]⟩
    -- a matching session: an initiator whose `Sid` names the received `XB`
    have hown : ∀ ss i4 i5 C D ms, ActionAt trP.erase i4 (LAction.user (Action.Sid ss C D ms)) →
        ActionAt trP.erase i5 (LAction.user (Action.Match s ms)) →
        ∃ l, ltkOk l A (trP.prefix i4) ∧ ephOk ss A (trP.prefix i4) ∧ ephPos trP.erase ss ∧
          (XB = hx2 l ss ∨ ∃ YA', XB = node "pair" [hx2 l ss, YA']) := by
      intro ss i4 i5 C D ms h4 h5
      obtain rfl := match_same_event trace_disjoint h hlin h5 hM
      obtain ⟨ri5, hri5, hm5⟩ := h5
      obtain rfl := eventLoggedAt_unique hri5 hjR'
      rw [hriR] at hm5
      simp only [respActs, List.mem_cons, List.not_mem_nil, or_false, LAction.user.injEq, reduceCtorEq, false_or,
        Action.Match.injEq, true_and] at hm5
      subst hm5
      have hssp := sid_pos hinv h4
      obtain ⟨l, hlk, hse, -, hf⟩ := sid_inv hinv h4
      rcases hf with hf | ⟨YA', hf⟩ | ⟨XB', hf⟩
      · obtain ⟨rfl, rfl, -, hx⟩ := tuple4_inj hf
        exact ⟨l, hlk, hse, hssp, .inl hx⟩
      · obtain ⟨rfl, rfl⟩ := tuple_12 (by simp) (by simp) hf
        exact ⟨l, hlk, hse, hssp, .inr ⟨YA', tuple_fourth_pair hf⟩⟩
      · exact absurd (tuple_third (by simp) (by simp) hf) (Ne.symm resp_ne_init)
    by_cases hex : ∃ ss i4 i5 C D ms, ActionAt trP.erase i4 (LAction.user (Action.Sid ss C D ms)) ∧
        ActionAt trP.erase i5 (LAction.user (Action.Match s ms))
    · obtain ⟨ss, i4, i5, C, D, ms, h4, h5⟩ := hex
      obtain ⟨-, hAs, hBss, hAB, hsss⟩ := hmatch ss i4 i5 C D ms ⟨h4, h5⟩
      obtain ⟨l', hl'k, hsse, hssp, hXBe⟩ := hown ss i4 i5 C D ms h4 h5
      have hi4 := actionAt_le_length h4
      obtain ⟨hk2, hkc⟩ := known_corrupt hinv hK
      rw [hke, ek] at hkc hk2
      rcases kdf_corrupt kdf_role (by decide) hkc with ⟨tid, i, hi', hd⟩ | hargs
      · rcases rev_resp hinv hm.2 hd with rfl | ⟨j', hj'⟩
        · exact hns ⟨i, hi'⟩
        · exact (hmatch tid j' jR B A _ ⟨hj', hM⟩).1 ⟨i, hi'⟩
      · have ht := hargs _ (List.mem_singleton.2 rfl)
        have h1 := comp_corrupt hk2 ht (pub "g" ^ₜ s) (by simp)
        have h2 := comp_corrupt hk2 ht (XB ^ₜ inv(lkR)) (by simp)
        refine combo ?_ ?_ hAs hBss hAB hsss
        · have hp := gx_part hm.2 h1
          rw [hfull] at hp ⊢
          exact half_rev hinv hi1 hm hmp hlI hlI (fun a => by rw [fw_atomic hm.2]; simp) hp
        · rcases hXBe with rfl | ⟨YA', rfl⟩
          · have hlR : lkR ≠ ss := fun he => reg_ne_pos (regAt_later (prefix_erase_le trP i1) hl.2.2) (he ▸ hssp)
            have hl'R : l' ≠ ss := fun he => reg_ne_pos (regAt_later (prefix_erase_le trP i4) hl'k.2.2) (he ▸ hssp)
            rw [half_eq hl.2.1 hl'k.2.1 hsse.2 hlR hl'R] at h2
            have hp := (exp_corrupt_iff.1 h2).2
            rw [hfull] at hp ⊢
            exact half_rev hinv hi4 hsse hssp hl hl'k (fw_half hl.2.1 hl'k.2.1 hsse.2) hp
          · -- `XB` is a pair: `X = XB^inv(lkR)` needs `lkR`
            rw [ex, einv, mkExp_node (by decide) (by decide)
              (ne_one_of_fw (a := lkR) (by rw [fw_mkInv, fw_atomic hl.2.1]; simp))] at h2
            have hp := (exp_corrupt_iff.1 h2).2
            rw [hfull] at hp ⊢
            exact .inr (ltk_rev hl (inv_rev hinv hl.2.1 hp))
    · obtain ⟨hnE, hnB⟩ := hnomatch hex
      rcases hmac with (⟨ss, R', I', YA', XB', j, hmsg, -⟩ | ⟨ss, I', R', XB', YA', j, hmsg, hj⟩) | hkp
      · exact resp_ne_init (tuple5_inj hmsg).1.symm
      · obtain ⟨-, rfl, rfl, rfl, rfl⟩ := tuple5_inj hmsg
        exact hex ⟨ss, j, jR, B, A, _, actionAt_later hpi hj, hM⟩
      · have hc : (k.label (trP.prefix i1)).IsCorrupt (trP.prefix i1).erase := corrupt_of_canFlow hkp.2
        rw [hke, ek] at hc
        rcases kdf_corrupt kdf_role (by decide) hc with ⟨tid, i, hi', hd⟩ | hargs
        · rcases rev_resp hinv hm.2 (derived_later hpi hd) with rfl | ⟨j', hj'⟩
          · exact hns ⟨i, actionAt_later hpi hi'⟩
          · exact hex ⟨tid, j', jR, B, A, _, hj', hM⟩
        · have hs := tuple_corrupt sig_known rfl (hargs _ (List.mem_singleton.2 rfl))
            (pub "g" ^ₜ s) (by simp)
          have hsi : (pub "g" ^ₜ s).Invariant (trP.prefix i1) := exp_Inv (pub_publishable "g" _).1 hm.1.1
          rw [label_trP (Bytes.wellFormed_of_invariant _ _ hsi)] at hs
          rcases half_rev hinv (Nat.le_refl i1) hm hmp hlI hlI (fun a => by rw [fw_atomic hm.2]; simp)
            (gx_part hm.2 hs) with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact hnE ⟨r, actionAt_later hpi hr⟩
          · rw [Trace.erase_prefix] at hr
            obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
            exact hnB ⟨r, hr', hlt⟩

end DH2_original

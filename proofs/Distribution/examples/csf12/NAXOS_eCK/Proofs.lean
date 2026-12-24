/-
  Design document §16 (D68): `eCK_key_secrecy` of `examples/csf12/NAXOS_eCK.spthy` (NAXOS in the
  eCK model: the exponents are hashes `h1(<esk, lk>)` of an ephemeral and a long-term key), proven
  with Bob DyLean's methodology.

  The labels: long-term keys are corrupt once `LtkRev` of their agent is logged, ephemeral keys
  once `EphkRev` of them is; an exponent `h1(<esk, lk>)` once both are (the meet of its arguments,
  as for any free constructor); `h2` is a key derivation whose label is corrupt also once a
  session that accepted the key revealed it.

  The initiator's key is `h2(<Y^lkI, pkR^x, Y^x, I, R>)` with `x = h1(<eskI, lkI>)` (the
  responder's is symmetric). If the attacker knows it, either all components are corrupt, or a
  session that accepted the same key revealed it.
  * All corrupt: with a matching session (whose half-key is `Y = g^y`), `Y^x = g^(y*x)` needs `x`
    or `y`, which the eCK conditions on a matching session exclude; without one, `pkR^x` needs the
    peer's key or `x`, which the conditions without a matching session exclude.
  * A revealed session with the same key is the test session (equal `pkR^x` give equal `x`), or a
    responder whose received `X'` and half-key are the test's, so a matching session. An agent may
    have several keys: if the responder used another key of `R`, then `X'^lkR' = (g^lR)^x` makes
    `X' = g^(lR*x/lkR')`, which the third component rules out when a session matches, and which the
    attacker could not have sent otherwise, as `R`'s keys are not revealed (`pub_two_atoms`).
  The test session's `Match` actions are those of one rule instance (`match_same_event`, from
  `Linear` and the uniqueness of fresh values), so a matching session matches the test's own.

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` (design document §17, item 2); `TraceDisjoint` (§17, item 1).
-/
import Distribution.examples.csf12.NAXOS_eCK.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace NAXOS_eCK

#tamarin_proof_traces roles [("h2", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## One instance per session -/

/-- **The `Match` actions of a session are those of one rule instance**: an initiator's (of
    `Init_2`, which consumes the linear `Init_1` fact of its ephemeral key, stored once) or a
    responder's (of `Resp_1`, which generates its ephemeral key). -/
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
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [generate_ltk] at hact
    · simp [Init_1] at hact
    · simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Match.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl3 : hs.length = 3 := by have := hstep.checks.1; simpa [Init_2] using this
      match hs, hl3 with
      | [h1, h2, h3], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.Init_1 σ.eskI σ.I σ.R σ.lkI σ.hkI)), h1)
          (by simp [Init_2])
        obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hst
        rcases mem_rules hstep0.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [generate_ltk, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
          | 1, _ => simp at hf
        · simp only [Init_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ =>
            simp only [List.getElem_cons_zero, Fact.Init_1.injEq] at hf
            refine .inr ⟨_, _, pre0, σ0, hs0, hri, by simp [Rule.instAt, mkInstance, Init_2, Prem.isLinear],
              hstep0, rfl, ?_⟩
            (rw [← hf.1]; try dsimp only [Init_1.eskI, Init_1.exI, Init_1.hkI]; rw [freshVec_get _ _ 0 (by decide)])
          | 1, _ => simp at hf
        · simp [Init_2] at hc hf
        · simp only [Resp_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
          | 1, _ => simp at hf
        · simp [Sessk_reveal] at hc
        · simp [Ltk_reveal] at hc
        · simp [Ephk_reveal] at hc
    · simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Match.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      exact .inl ⟨pre, σ, hs, hstep, rfl, freshVec_get _ _ 0 (by decide)⟩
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

/-! ## Labels, usages and the messages -/

def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkRev A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "NAXOSLtk", tag := "", data := some A }

def ephLabel (s : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.EphkRev s))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ephUsage : Usage := { type := "NAXOSEph", tag := "", data := none }

/-- The session `tid` accepted the key `k`. -/
def derived (tr : ExecTrace) (tid k : Bytes) : Prop := ∃ j A B, ActionAt tr j (LAction.user (Action.Accept tid A B k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {tid k : Bytes} (h : derived tr1 tid k) :
    derived tr2 tid k :=
  let ⟨j, A, B, h⟩ := h; ⟨j, A, B, actionAt_later hle h⟩

def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧ derived tr tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, hi, hd⟩ => ⟨tid, i, actionAt_later hle hi, derived_later hle hd⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ args := revLabel (node "h2" args)

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- `g^z`. -/
abbrev gx (z : Bytes) : Bytes := pub "g" ^ₜ z

/-- The exponent `h1(<esk, lk>)`. -/
abbrev hx (e l : Bytes) : Bytes := h1(⟪e, l⟫)

/-- The initiator's key `h2(<Y^lkI, (g^lR)^x, Y^x, I, R>)`. -/
abbrev keyI (Y lkI lR x I R : Bytes) : Bytes :=
  h2(⟪Y ^ₜ lkI, gx lR ^ₜ x, Y ^ₜ x, I, R⟫)

/-- The responder's key `h2(<(g^lI)^y, X^lkR, X^y, I, R>)`. -/
abbrev keyR (X lkR lI y I R : Bytes) : Bytes :=
  h2(⟪gx lI ^ₜ y, X ^ₜ lkR, X ^ₜ y, I, R⟫)

def ltkOk (l A : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr

def ephOk (e : Bytes) (tr : ProofTrace) : Prop :=
  e.Invariant tr ∧ e.label tr = ephLabel e ∧ e.HasUsage ephUsage tr

/-- An initiator accepted. -/
def accI (s I R k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ lkI lR Y, ltkOk lkI I tr ∧ isFresh lkI = true ∧ ltkOk lR R tr ∧ isFresh lR = true ∧
    ephOk s tr ∧ isFresh s = true ∧ IsNormal sig Y ∧ Y.Publishable tr ∧ k = keyI Y lkI lR (hx s lkI) I R ∧
    acts = [LAction.user (Action.Accept s I R k),
      LAction.user (Action.Sid s ⟪pub "Init", I, R, gx (hx s lkI), Y⟫),
      LAction.user (Action.Match s ⟪pub "Resp", R, I, gx (hx s lkI), Y⟫)]

/-- A responder accepted. -/
def accR (s R I k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ lkR lI X, ltkOk lkR R tr ∧ isFresh lkR = true ∧ ltkOk lI I tr ∧ isFresh lI = true ∧
    ephOk s tr ∧ isFresh s = true ∧ IsNormal sig X ∧ X.Publishable tr ∧ k = keyR X lkR lI (hx s lkR) I R ∧
    acts = [LAction.user (Action.Accept s R I k),
      LAction.user (Action.Sid s ⟪pub "Resp", R, I, X, gx (hx s lkR)⟫),
      LAction.user (Action.Match s ⟪pub "Init", I, R, X, gx (hx s lkR)⟫)]

/-- A session's `Sid`: its own half-key is `g^h1(<s, l>)` for a key `l` of its agent. -/
def sidOk (s ms : Bytes) (tr : ProofTrace) : Prop :=
  ((∃ I R l Y, ms = ⟪pub "Init", I, R, gx (hx s l), Y⟫ ∧ ltkOk l I tr ∧ isFresh l = true) ∨
    (∃ R I l X, ms = ⟪pub "Resp", R, I, X, gx (hx s l)⟫ ∧ ltkOk l R tr ∧ isFresh l = true)) ∧
    ephOk s tr ∧ isFresh s = true

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => ltkOk l A tr
    | .Pk A p => ∃ l, p = gx l ∧ ltkOk l A tr ∧ isFresh l = true
    | .Init_1 e I _ l hk => ltkOk l I tr ∧ isFresh l = true ∧ ephOk e tr ∧ isFresh e = true ∧ hk = gx (hx e l)
    | .Ephk s ek => ek = s ∧ ephOk s tr
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "h2" [x]) ∧ derived tr.erase tid k
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A l => exact lift3 hle h
    | Pk A p => obtain ⟨l, rfl, h, hf⟩ := h; exact ⟨l, rfl, lift3 hle h, hf⟩
    | Init_1 e I R l hk =>
      obtain ⟨hl, hlf, he', hef, hk⟩ := h
      exact ⟨lift3 hle hl, hlf, lift3 hle he', hef, hk⟩
    | Ephk s ek => obtain ⟨rfl, h⟩ := h; exact ⟨rfl, lift3 hle h⟩
    | Sessk tid k =>
      obtain ⟨hk, hx, hd⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, derived_later he hd⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Accept s A B k => accI s A B k acts tr ∨ accR s A B k acts tr
    | .Sid s ms => sidOk s ms tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages and Diffie-Hellman values -/

theorem eh1 (xs : List Bytes) : app sig "h1" xs = node "h1" xs := app_free sig_known rfl (by decide)
theorem eh2 (xs : List Bytes) : app sig "h2" xs = node "h2" xs := app_free sig_known rfl (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e
theorem kdf_role : AppRoles.role "h2" = some .kdf := rfl
theorem kdf_nr : "h2" ∉ reserved := by decide

/-- A Diffie-Hellman atom: a fresh value or an application of another symbol. -/
def DA (x : Bytes) : Prop := dhFactors x = [(x, 1)] ∧ x ≠ node "one" []

theorem da_fresh (hbd : BytesDisjoint) {x : Bytes} (h : isFresh x = true) : DA x :=
  ⟨dhFactors_of_none (view_of_fresh hbd h), ne_one_of_view (view_of_fresh hbd h)⟩

theorem da_hx (e l : Bytes) : DA (hx e l) := by
  rw [hx, eh1]; exact ⟨dhFactors_atom_of_not_dh (by decide), node_ne_one_of (by decide)⟩

/-- A fresh value is not an exponent `h1(…)`. -/
theorem fresh_ne_hx (hbd : BytesDisjoint) {l e l' : Bytes} (h : isFresh l = true) : l ≠ hx e l' := by
  intro he
  have hv := view_of_fresh hbd h
  rw [he, hx, eh1, view_node] at hv
  cases hv

theorem hx_inj {e l e' l' : Bytes} (h : hx e l = hx e' l') : e = e' ∧ l = l' := by
  rw [hx, hx, eh1, eh1] at h
  have h' := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h'
  have := tuple_inj sig_known rfl (by simp) h'
  simpa using this

theorem gxe (hbd : BytesDisjoint) {z : Bytes} (h : DA z) : gx z = node "exp" [pub "g", z] := by
  rw [gx, ex]; exact mkExp_atom (hbd.app_lit _) h.2

theorem gx_inj (hbd : BytesDisjoint) {a b : Bytes} (ha : DA a) (hb : DA b) (h : gx a = gx b) : a = b := by
  rw [gxe hbd ha, gxe hbd hb] at h
  have := (node_inj h).2
  simp only [List.cons.injEq, and_true, true_and] at this
  exact this

theorem fw2 {p q : Bytes} (hp : DA p) (hq : DA q) (z : Bytes) :
    fw (dhFactors (mkMult [p, q])) z = (if p = z then 1 else 0) + (if q = z then 1 else 0) := by
  simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atomic hp.1,
    fw_atomic hq.1]

theorem mult_ne_one {p q : Bytes} (hp : DA p) (hq : DA q) : mkMult [p, q] ≠ node "one" [] :=
  ne_one_of_fw (a := p) (by rw [fw2 hp hq]; by_cases e : q = p <;> simp [e])

/-- `(g^a)^b = g^(a*b)`. -/
theorem dhe (hbd : BytesDisjoint) {a b : Bytes} (ha : DA a) (hb : DA b) :
    gx a ^ₜ b = node "exp" [pub "g", mkMult [a, b]] := by
  rw [gxe hbd ha, ex, mkExp_exp hb.2 (mult_ne_one ha hb)]

/-- `(g^e0)^b = g^(e0*b)` for a normal exponent with an atom of nonzero exponent. -/
theorem dhe0 {e0 b : Bytes} (hb : DA b) (hne : mkMult [e0, b] ≠ node "one" []) :
    (node "exp" [pub "g", e0]) ^ₜ b = node "exp" [pub "g", mkMult [e0, b]] := by
  rw [ex, mkExp_exp hb.2 hne]

/-- The exponents of `e0` in `e0*l = a*b`. -/
theorem fw_solve {e0 l a b : Bytes} (hl : DA l) (ha : DA a) (hb : DA b)
    (hM : mkMult [e0, l] = mkMult [a, b]) (z : Bytes) :
    fw (dhFactors e0) z = (if a = z then 1 else 0) + (if b = z then 1 else 0) - (if l = z then 1 else 0) := by
  have := congrArg (fun r => fw (dhFactors r) z) hM
  simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atomic hl.1,
    fw_atomic ha.1, fw_atomic hb.1] at this
  omega

/-- A normal exponent with the exponents of an atom. -/
theorem normal_atom {e0 x : Bytes} (he : DHC e0) (hx : DA x) (h : mkMult [e0] = mkMult [x]) : e0 = x := by
  rwa [he.mcanon, mkMult_atom hx.1] at h

/-- **Two key materials of atoms are equal only with the same exponents.** -/
theorem dh2 (hbd : BytesDisjoint) {a b c d : Bytes} (ha : DA a) (hb : DA b) (hc : DA c) (hd : DA d)
    (h : gx a ^ₜ b = gx c ^ₜ d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [dhe hbd ha hb, dhe hbd hc hd] at h
  have hM := (node_inj h).2
  simp only [List.cons.injEq, true_and, and_true] at hM
  have hf := congrArg (fun r => fw (dhFactors r) a) hM
  simp only [fw2 ha hb, fw2 hc hd] at hf
  have cancel : ∀ {p q : Bytes}, DA p → DA q → mkMult [p] = mkMult [q] → p = q :=
    fun hp hq h' => by rwa [mkMult_atom hp.1, mkMult_atom hq.1] at h'
  by_cases hac : c = a
  · subst hac
    rw [mkMult_comm c b, mkMult_comm c d] at hM
    exact .inl ⟨rfl, cancel hb hd (mkMult_cancel hM)⟩
  · by_cases had : d = a
    · subst had
      rw [mkMult_comm d b] at hM
      exact .inr ⟨rfl, cancel hb hc (mkMult_cancel hM)⟩
    · exfalso; revert hf; by_cases e1 : b = a <;> simp [hac, had, e1]

/-- A corrupt `(g^y)^x`: one of the two exponents is corrupt. -/
theorem dh_corrupt (hbd : BytesDisjoint) {x y : Bytes} {tr : ProofTrace} {trL : ExecTrace} (hx : DA x) (hy : DA y)
    (h : ((gx y ^ₜ x).label tr).IsCorrupt trL) : (x.label tr).IsCorrupt trL ∨ (y.label tr).IsCorrupt trL := by
  rw [dhe hbd hy hx] at h
  exact exp_mult_corrupt hx.1 hy.1 h

theorem shape_h1 (xs : List Bytes) : shape "h1" xs = .other := by
  rw [shape_of_not_reserved (by decide)]
  rfl

/-- An exponent `h1(<e, l>)` is corrupt only if both `e` and `l` are. -/
theorem hx_corrupt {e l : Bytes} {tr : ProofTrace} {trL : ExecTrace} (h : ((hx e l).label tr).IsCorrupt trL) :
    (e.label tr).IsCorrupt trL ∧ (l.label tr).IsCorrupt trL := by
  rw [hx, eh1, node_label] at h
  unfold labelRule at h
  rw [if_neg (by decide), shape_h1] at h
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet] at h
  have := tuple_corrupt sig_known rfl h.1
  exact ⟨this e (by simp), this l (by simp)⟩

theorem hx_Invariant {e l : Bytes} {tr : ProofTrace} (he : e.Invariant tr) (hl : l.Invariant tr) :
    (hx e l).Invariant tr := by
  rw [hx, eh1]
  refine (node_Invariant _ _ _).2 ⟨?_, by rw [shape_h1]; trivial⟩
  simp only [List.mem_singleton, forall_eq]
  exact tuple_Invariant sig_known rfl (by simp) (by simp [he, hl])

theorem gx_publishable (hbd : BytesDisjoint) {z : Bytes} {tr : ProofTrace} (hz : DA z) (hzi : z.Invariant tr) :
    (gx z).Publishable tr := by
  rw [gxe hbd hz]
  exact exp_atom_publishable (pub_publishable "g" tr) hzi hz.1

/-- A publishable `g^e0` with two distinct atoms of nonzero exponent that are not corrupt:
    impossible, as its label needs all its atoms but one to be corrupt. -/
theorem pub_two_atoms {trP : ProofTrace} {j : Nat} {e0 p q : Bytes}
    (hp : (node "exp" [pub "g", e0]).Publishable (trP.prefix j)) (hpq : p ≠ q)
    (hfp : fw (dhFactors e0) p ≠ 0) (hfq : fw (dhFactors e0) q ≠ 0)
    (hcp : ¬ (p.label trP).IsCorrupt trP.erase) (hcq : ¬ (q.label trP).IsCorrupt trP.erase) : False := by
  have hw := Bytes.wellFormed_of_invariant _ _ hp.1
  have hc : ((node "exp" [pub "g", e0]).label (trP.prefix j)).IsCorrupt trP.erase :=
    corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP j)) hp.2)
  rw [Bytes.label.mono _ _ _ (Trace.prefix_le trP j) hw] at hc
  exact (dhPart_corrupt_two (exp_corrupt_iff.1 hc).2 hpq hfp hfq).elim hcp hcq

theorem exp_Inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (a ^ₜ b).Invariant tr := by
  rw [ex]; exact mkExp_Invariant ha hb

theorem key_Invariant {xs : List Bytes} {tr : ProofTrace} (hne : xs ≠ []) (h : ∀ a ∈ xs, a.Invariant tr) :
    h2(tuple sig xs).Invariant tr := by
  rw [eh2]
  exact (node_Invariant_kdf kdf_role kdf_nr _ _).2 (by
    simp only [List.mem_singleton, forall_eq]
    exact tuple_Invariant sig_known rfl hne h)

theorem resp_ne_init : pub "Resp" ≠ pub "Init" := fun h => by have := pub_inj h; simp at this

theorem key_inj {xs ys : List Bytes} (hl : xs.length = ys.length)
    (h : node "h2" [tuple sig xs] = h2(tuple sig ys)) : xs = ys := by
  rw [eh2] at h
  have h' := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h'
  exact tuple_inj sig_known rfl hl h'

/-! ## The rules keep the invariant -/

theorem generate_ok (hbd : BytesDisjoint) :
    RuleInvF generate_ltk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, generate_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h0 : ltkOk fr[0] σ.A tr' := lift3 hle (hfr 0 (by decide))
  have hf := (hpos 0 (by decide)).1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [generate_ltk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨fr[0], rfl, h0, hf⟩
  · intro m hm
    simp only [generate_ltk, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd (da_fresh hbd hf) h0.1⟩

theorem init1_ok (hbd : BytesDisjoint) : RuleInvF Init_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨-, hlf, -⟩ := hwf
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.lkI))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at hp
  refine ⟨by simp [eventInv_mkInstance, Init_1], ?_⟩
  intro tr' hle _ _
  have he : ephOk fr[0] tr' := lift3 hle (hfr 0 (by decide))
  have hef := (hpos 0 (by decide)).1
  have hl : ltkOk σ.lkI σ.I tr' := lift3 hle hp
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hl, hlf, he, hef, rfl⟩
    · exact ⟨rfl, he⟩
  · intro m hm
    simp only [Init_1, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd (da_hx _ _) (hx_Invariant he.1 hl.1)⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hI, hR, -, -, -, hYn⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.eskI σ.I σ.R σ.lkI σ.hkI))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hl, hlf, he, hef, hhk⟩ := h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R σ.pkR))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨lR, hpk, hlR, hlRf⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In σ.Y)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h3
  have hxi := hx_Invariant he.1 hl.1
  have hpki : σ.pkR.Invariant tr := by rw [hpk]; exact (gx_publishable hbd (da_fresh hbd hlRf) hlR.1).1
  have hk : h2(⟪(σ.Y) ^ₜ (σ.lkI), (σ.pkR) ^ₜ (hx σ.eskI σ.lkI),
      (σ.Y) ^ₜ (hx σ.eskI σ.lkI), σ.I, σ.R⟫).Invariant tr :=
    key_Invariant (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨exp_Inv h3.1 hl.1, exp_Inv hpki hxi, exp_Inv h3.1 hxi, (isPub_publishable hI tr).1,
        (isPub_publishable hR tr).1⟩)
  have hacc : accI σ.eskI σ.I σ.R h2(⟪(σ.Y) ^ₜ (σ.lkI),
      (σ.pkR) ^ₜ (hx σ.eskI σ.lkI), (σ.Y) ^ₜ (hx σ.eskI σ.lkI), σ.I, σ.R⟫)
      ((Init_2.actions σ fr).map LAction.user) tr :=
    ⟨hk, σ.lkI, lR, σ.Y, hl, hlf, hlR, hlRf, he, hef, hYn, h3, by rw [hpk], by simp [Init_2, hhk]⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .inl hacc
    · exact ⟨.inl ⟨σ.I, σ.R, σ.lkI, σ.Y, by rw [hhk], hl, hlf⟩, he, hef⟩
    · trivial
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.Accept σ.eskI σ.I σ.R h2(tuple sig
    [(σ.Y) ^ₜ (σ.lkI), (σ.pkR) ^ₜ (hx σ.eskI σ.lkI), (σ.Y) ^ₜ (hx σ.eskI σ.lkI), σ.I, σ.R]))
    (by simp only [Init_2]; exact List.mem_cons_self)
  refine ⟨?_, by simp [Init_2]⟩
  intro c hc
  simp only [Init_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh2 _⟩, j, σ.I, σ.R, hj⟩⟩

theorem resp1_ok (hbd : BytesDisjoint) : RuleInvF Resp_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨hR, hlf, hI, -, hXn⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.lkR))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I σ.pkI))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨lI, hpk, hlI, hlIf⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In σ.X)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h3
  have he : ephOk fr[0] tr := hfr 0 (by decide)
  have hef := (hpos 0 (by decide)).1
  have hyi := hx_Invariant he.1 h1.1
  have hpki : σ.pkI.Invariant tr := by rw [hpk]; exact (gx_publishable hbd (da_fresh hbd hlIf) hlI.1).1
  have hk : h2(⟪(σ.pkI) ^ₜ (hx fr[0] σ.lkR), (σ.X) ^ₜ (σ.lkR),
      (σ.X) ^ₜ (hx fr[0] σ.lkR), σ.I, σ.R⟫).Invariant tr :=
    key_Invariant (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨exp_Inv hpki hyi, exp_Inv h3.1 h1.1, exp_Inv h3.1 hyi, (isPub_publishable hI tr).1,
        (isPub_publishable hR tr).1⟩)
  have hacc : accR fr[0] σ.R σ.I h2(⟪(σ.pkI) ^ₜ (hx fr[0] σ.lkR),
      (σ.X) ^ₜ (σ.lkR), (σ.X) ^ₜ (hx fr[0] σ.lkR), σ.I, σ.R⟫)
      ((Resp_1.actions σ fr).map LAction.user) tr :=
    ⟨hk, σ.lkR, lI, σ.X, h1, hlf, hlI, hlIf, he, hef, hXn, h3, by rw [hpk], rfl⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .inr hacc
    · exact ⟨.inr ⟨σ.R, σ.I, σ.lkR, σ.X, rfl, h1, hlf⟩, he, hef⟩
    · trivial
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged ⟨_, hlog⟩ (a := Action.Accept fr[0] σ.R σ.I h2(tuple sig
    [(σ.pkI) ^ₜ (hx fr[0] σ.lkR), (σ.X) ^ₜ (σ.lkR), (σ.X) ^ₜ (hx fr[0] σ.lkR), σ.I, σ.R]))
    (by simp only [Resp_1]; exact List.mem_cons_self)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨rfl, lift3 hle he⟩
    · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh2 _⟩, j, σ.R, σ.I, hj⟩
  · intro m hm
    simp only [Resp_1, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd (da_hx _ _) (hx_Invariant (lift3 hle he).1 (lift3 hle h1).1)⟩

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
  rw [hkx, node_label_kdf kdf_role kdf_nr]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  left
  show (revLabel (node "h2" [x])).IsCorrupt trL
  rw [← hkx]
  exact ⟨σ.tid, i, actionAt_later hleL hi, derived_later hleL (derived_later he hd)⟩⟩

theorem ltk_ok : RuleInv Ltk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Ltk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.lkA))) (by simp [Ltk_reveal])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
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
  obtain ⟨hse, hl, hlab, -⟩ := h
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
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, generate_ok hbd⟩
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, (init2_ok hbd).toF⟩
  · exact ⟨_, resp1_ok hbd⟩
  · exact ⟨_, sessk_ok.toF⟩
  · exact ⟨_, ltk_ok.toF⟩
  · exact ⟨_, ephk_ok.toF⟩

/-! ## The lemma -/

theorem eph_rev {trP : ProofTrace} {j : Nat} {e : Bytes} (he : ephOk e (trP.prefix j))
    (h : (e.label trP).IsCorrupt trP.erase) : ∃ r, ActionAt trP.erase r (LAction.user (Action.EphkRev e)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ he.1), he.2.1] at h; exact h

theorem ltk_rev {trP : ProofTrace} {j : Nat} {l A : Bytes} (hl : ltkOk l A (trP.prefix j))
    (h : (l.label trP).IsCorrupt trP.erase) : ∃ r, ActionAt trP.erase r (LAction.user (Action.LtkRev A)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ hl.1), hl.2.1] at h; exact h

theorem ltk_nc {trP : ProofTrace} {j : Nat} {l A : Bytes} (hl : ltkOk l A (trP.prefix j))
    (hn : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.LtkRev A))) : ¬ (l.label trP).IsCorrupt trP.erase :=
  fun h => hn (ltk_rev hl h)

/-- A corrupt exponent `h1(<e, l>)`: `l`'s agent's key and `e` are revealed. -/
theorem hx_rev {trP : ProofTrace} {j j' : Nat} {e l A : Bytes} (he : ephOk e (trP.prefix j))
    (hl : ltkOk l A (trP.prefix j')) (h : ((hx e l).label trP).IsCorrupt trP.erase) :
    (∃ r, ActionAt trP.erase r (LAction.user (Action.LtkRev A))) ∧
      ∃ r, ActionAt trP.erase r (LAction.user (Action.EphkRev e)) :=
  let ⟨h1, h2⟩ := hx_corrupt h; ⟨ltk_rev hl h2, eph_rev he h1⟩

/-- A component of a known key, corrupt with its label on the whole trace. -/
theorem comp_corrupt {trP : ProofTrace} {k : Nat} {xs : List Bytes}
    (h2 : (node "h2" [tuple sig xs]).Invariant (trP.prefix k))
    (hc : ((tuple sig xs).label (trP.prefix k)).IsCorrupt trP.erase) (d : Bytes) (hd : d ∈ xs) :
    (d.label trP).IsCorrupt trP.erase := by
  have h := tuple_corrupt sig_known rfl hc d hd
  have hi := tuple_args_Invariant sig_known rfl (((node_Invariant_kdf kdf_role kdf_nr _ _).1 h2) _
    (List.mem_singleton.2 rfl)) d hd
  rwa [label_trP (Bytes.wellFormed_of_invariant _ _ hi)] at h

theorem dhc (hbd : BytesDisjoint) {X : Bytes} (h : IsNormal sig X) : DHC X := isNormal_dhc hbd sig_known rfl rfl h

/-- A product with an atom of nonnegative exponent in `e0` is not `one`. -/
theorem mult0_ne_one {e0 b : Bytes} (hb : DA b) (h : 0 ≤ fw (dhFactors e0) b) : mkMult [e0, b] ≠ node "one" [] :=
  ne_one_of_fw (a := b) (by
    simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atomic hb.1]
    simp only [↓reduceIte]; omega)

/-- **`eCK_key_secrecy`**, proven with Bob DyLean's methodology. -/
theorem eCK_key_secrecy_proof : eCK_key_secrecy := by
  have hbd : BytesDisjoint := bytes_disjoint
  have hdj : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin _ i1 i2 Test A B k ⟨hi, hK⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  refine Classical.byContradiction fun hno => ?_
  simp only [not_or] at hno
  obtain ⟨h1a, h1b, h2, h3⟩ := hno
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI Test A B k ri.actions (trP.prefix i1) ∨ accR Test A B k ri.actions (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨hk2, hkc⟩ := known_corrupt hinv hK
  rcases hev with ⟨-, lkI, lR, Y, hlI, hlIf, hlR, hlRf, he, hef, hYn, hYp, rfl, hacts⟩ |
      ⟨-, lkR, lI, X, hlR, hlRf, hlI, hlIf, he, hef, hXn, hXp, rfl, hacts⟩
  · -- the test session is an initiator: `A = I`, `B = R`, `x = h1(<Test, lkI>)`
    have dx := da_hx Test lkI
    have dlR := da_fresh hbd hlRf
    have hM : ActionAt trP.erase i1 (LAction.user (Action.Match Test
        ⟪pub "Resp", B, A, gx (hx Test lkI), Y⟫)) := ⟨ri, hri, by rw [hacts]; simp⟩
    -- a matching session matches the test's own `Match`: a responder of `B` whose half-key is `Y`
    have hms : ∀ MS i3 i4 ms, ActionAt trP.erase i3 (LAction.user (Action.Sid MS ms)) →
        ActionAt trP.erase i4 (LAction.user (Action.Match Test ms)) →
        ∃ l, Y = gx (hx MS l) ∧ ltkOk l B (trP.prefix i3) ∧ ephOk MS (trP.prefix i3) := by
      intro MS i3 i4 ms h3' h4
      obtain rfl := match_same_event hdj h hlin h4 hM
      obtain ⟨r4, hr4, hm4⟩ := h4
      obtain rfl := eventLoggedAt_unique hr4 hri
      rw [hacts] at hm4
      simp only [List.mem_cons, List.not_mem_nil, or_false, LAction.user.injEq, reduceCtorEq, false_or,
        Action.Match.injEq, true_and] at hm4
      subst hm4
      obtain ⟨r3, hr3, hm3⟩ := h3'
      have hsid : sidOk MS _ (trP.prefix i3) := Trace.eventInv_of_eventLoggedAt r3 i3 trP hinv hr3 _ hm3
      obtain ⟨hf, hMe, -⟩ := hsid
      rcases hf with ⟨I', R', l, Y', hf, -, -⟩ | ⟨R', I', l, X', hf, hl', -⟩
      · exact absurd (tuple_head hf) resp_ne_init
      · have := tuple_inj sig_known rfl (by simp) hf
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨-, rfl, rfl, -, hY⟩ := this
        exact ⟨l, hY, hl', hMe⟩
    simp only [keyI] at hkc hk2
    rw [eh2] at hkc hk2
    rcases kdf_corrupt kdf_role kdf_nr hkc with ⟨tid, i, hi', j, A', B', hj⟩ | hargs
    · -- a revealed session with the test's key
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accI tid A' B' _ rj.actions (trP.prefix j) ∨ accR tid A' B' _ rj.actions (trP.prefix j) :=
        Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      rcases hev' with ⟨-, lkI', lR', Y', hlI', hlIf', hlR', hlRf', he', hef', hYn', hYp', hke', hacts'⟩ |
          ⟨-, lkR', lI', X', hlR', hlRf', hlI', hlIf', he', hef', hXn', hXp', hke', hacts'⟩
      · -- an initiator: equal `(g^lR)^x` give the test session
        have hl := key_inj (by simp) hke'
        simp only [List.cons.injEq, and_true] at hl
        obtain ⟨-, hc2, -, -, -⟩ := hl
        rcases dh2 hbd dlR dx (da_fresh hbd hlRf') (da_hx tid lkI') hc2 with ⟨-, hxx⟩ | ⟨hlx, -⟩
        · obtain ⟨rfl, -⟩ := hx_inj hxx
          exact h1a ⟨i, hi'⟩
        · exact absurd hlx (fresh_ne_hx hbd hlRf)
      · -- a responder: its received `X'` and its half-key are the test's
        have hl := key_inj (by simp) hke'
        simp only [List.cons.injEq, and_true] at hl
        obtain ⟨-, hc2, hc3, rfl, rfl⟩ := hl
        have dy' := da_hx tid lkR'
        have dlR' := da_fresh hbd hlRf'
        rw [dhe hbd dlR dx, ex] at hc2
        obtain ⟨e0, rfl, hM0, hDe0⟩ := exp_solve' (dhc hbd hXn') dlR'.2
          (ne_of_fw (a := hx Test lkI) (by
            rw [fw_atomic dlR'.1, fw2 dlR dx]; simp [fresh_ne_hx hbd hlRf', fresh_ne_hx hbd hlRf])) hc2.symm
        have hf1 := fw_solve dlR' dlR dx hM0
        by_cases hRR : lkR' = lR
        · subst hRR
          rw [mkMult_comm lkR' (hx Test lkI)] at hM0
          obtain rfl := normal_atom hDe0 dx (mkMult_cancel hM0)
          rw [dhe0 dy' (mult_ne_one dx dy'), ex] at hc3
          obtain ⟨f0, rfl, hF0, hDf0⟩ := exp_solve' (dhc hbd hYn) dx.2
            (ne_of_fw (a := hx tid lkR') (by
              rw [fw_atomic dx.1, fw2 dx dy']; by_cases e : hx Test lkI = hx tid lkR' <;> simp [e])) hc3
          rw [mkMult_comm (hx Test lkI) (hx tid lkR')] at hF0
          obtain rfl := normal_atom hDf0 dy' (mkMult_cancel hF0)
          have hSid : ActionAt trP.erase j (LAction.user (Action.Sid tid ⟪pub "Resp", B, A,
              node "exp" [pub "g", hx Test lkI], node "exp" [pub "g", hx tid lkR']⟫)) :=
            ⟨rj, hrj, by rw [hacts']; simp [gxe hbd dy']⟩
          have hM' : ActionAt trP.erase i1 (LAction.user (Action.Match Test ⟪pub "Resp", B, A,
              node "exp" [pub "g", hx Test lkI], node "exp" [pub "g", hx tid lkR']⟫)) := by
            rw [← gxe hbd dx]; exact hM
          exact h1b ⟨tid, j, i1, _, ⟨hSid, hM'⟩, i, hi'⟩
        · -- another key `lkR'` of `R`
          by_cases hex : ∃ MS i3 i4 ms, ActionAt trP.erase i3 (LAction.user (Action.Sid MS ms)) ∧
              ActionAt trP.erase i4 (LAction.user (Action.Match Test ms))
          · obtain ⟨MS, i3, i4, ms, h3', h4⟩ := hex
            obtain ⟨l, hYe, -, -⟩ := hms MS i3 i4 ms h3' h4
            have hy0 : 0 ≤ fw (dhFactors e0) (hx tid lkR') := by
              rw [hf1]; simp [fresh_ne_hx hbd hlRf, fresh_ne_hx hbd hlRf']; split <;> omega
            rw [hYe, dhe hbd (da_hx MS l) dx, dhe0 dy' (mult0_ne_one dy' hy0)] at hc3
            have hM3 := (node_inj hc3).2
            simp only [List.cons.injEq, true_and, and_true] at hM3
            have := congrArg (fun r => fw (dhFactors r) lkR') hM3
            simp only [fw2 (da_hx MS l) dx, fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append,
              fw_atomic dy'.1] at this
            rw [hf1] at this
            have n1 : hx MS l ≠ lkR' := fun e => fresh_ne_hx hbd hlRf' e.symm
            have n2 : hx Test lkI ≠ lkR' := fun e => fresh_ne_hx hbd hlRf' e.symm
            have n3 : hx tid lkR' ≠ lkR' := fun e => fresh_ne_hx hbd hlRf' e.symm
            simp [n1, n2, n3, Ne.symm hRR] at this
          · have hnB : ¬∃ i5, ActionAt trP.erase i5 (LAction.user (Action.LtkRev B)) := fun hb => h3 ⟨hex, .inl hb⟩
            have n1 : hx Test lkI ≠ lR := fun e => fresh_ne_hx hbd hlRf e.symm
            have n2 : hx Test lkI ≠ lkR' := fun e => fresh_ne_hx hbd hlRf' e.symm
            refine pub_two_atoms hXp' (Ne.symm hRR) (p := lR) (q := lkR') ?_ ?_ (ltk_nc hlR hnB) (ltk_nc hlR' hnB)
            · rw [hf1]; simp [n1, hRR]
            · rw [hf1]; simp [n2, Ne.symm hRR]
    · -- all components are corrupt
      have ht := hargs _ (List.mem_singleton.2 rfl)
      by_cases hex : ∃ MS i3 i4 ms, ActionAt trP.erase i3 (LAction.user (Action.Sid MS ms)) ∧
          ActionAt trP.erase i4 (LAction.user (Action.Match Test ms))
      · obtain ⟨MS, i3, i4, ms, h3', h4⟩ := hex
        obtain ⟨l, hYe, hlM, hMe⟩ := hms MS i3 i4 ms h3' h4
        have hc3 := comp_corrupt hk2 ht (Y ^ₜ hx Test lkI) (by simp)
        rw [hYe] at hc3
        rcases dh_corrupt hbd dx (da_hx MS l) hc3 with hxc | hyc
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev he hlI hxc
          exact h2 ⟨MS, i3, i4, ms, ⟨h3', h4⟩, .inl ⟨a, b, ha, hb⟩⟩
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev hMe hlM hyc
          exact h2 ⟨MS, i3, i4, ms, ⟨h3', h4⟩, .inr ⟨a, b, ha, hb⟩⟩
      · have hc2 := comp_corrupt hk2 ht (gx lR ^ₜ hx Test lkI) (by simp)
        rcases dh_corrupt hbd dx dlR hc2 with hxc | hlc
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev he hlI hxc
          exact h3 ⟨hex, .inr ⟨a, b, ha, hb⟩⟩
        · exact h3 ⟨hex, .inl (ltk_rev hlR hlc)⟩
  · -- the test session is a responder: `A = R`, `B = I`, `y = h1(<Test, lkR>)`
    have dy := da_hx Test lkR
    have dlI := da_fresh hbd hlIf
    have dlR := da_fresh hbd hlRf
    have hM : ActionAt trP.erase i1 (LAction.user (Action.Match Test
        ⟪pub "Init", B, A, X, gx (hx Test lkR)⟫)) := ⟨ri, hri, by rw [hacts]; simp⟩
    have hms : ∀ MS i3 i4 ms, ActionAt trP.erase i3 (LAction.user (Action.Sid MS ms)) →
        ActionAt trP.erase i4 (LAction.user (Action.Match Test ms)) →
        ∃ l, X = gx (hx MS l) ∧ ltkOk l B (trP.prefix i3) ∧ ephOk MS (trP.prefix i3) := by
      intro MS i3 i4 ms h3' h4
      obtain rfl := match_same_event hdj h hlin h4 hM
      obtain ⟨r4, hr4, hm4⟩ := h4
      obtain rfl := eventLoggedAt_unique hr4 hri
      rw [hacts] at hm4
      simp only [List.mem_cons, List.not_mem_nil, or_false, LAction.user.injEq, reduceCtorEq, false_or,
        Action.Match.injEq, true_and] at hm4
      subst hm4
      obtain ⟨r3, hr3, hm3⟩ := h3'
      have hsid : sidOk MS _ (trP.prefix i3) := Trace.eventInv_of_eventLoggedAt r3 i3 trP hinv hr3 _ hm3
      obtain ⟨hf, hMe, -⟩ := hsid
      rcases hf with ⟨I', R', l, Y', hf, hl', -⟩ | ⟨R', I', l, X', hf, -, -⟩
      · have := tuple_inj sig_known rfl (by simp) hf
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨-, rfl, rfl, hX, -⟩ := this
        exact ⟨l, hX, hl', hMe⟩
      · exact absurd (tuple_head hf).symm resp_ne_init
    simp only [keyR] at hkc hk2
    rw [eh2] at hkc hk2
    rcases kdf_corrupt kdf_role kdf_nr hkc with ⟨tid, i, hi', j, A', B', hj⟩ | hargs
    · obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accI tid A' B' _ rj.actions (trP.prefix j) ∨ accR tid A' B' _ rj.actions (trP.prefix j) :=
        Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      rcases hev' with ⟨-, lkI', lR', Y', hlI', hlIf', hlR', hlRf', he', hef', hYn', hYp', hke', hacts'⟩ |
          ⟨-, lkR', lI', X', hlR', hlRf', hlI', hlIf', he', hef', hXn', hXp', hke', hacts'⟩
      · -- an initiator: its received `Y'` and its half-key are the test's
        have hl := key_inj (by simp) hke'
        simp only [List.cons.injEq, and_true] at hl
        obtain ⟨hc1, hc2, hc3, rfl, rfl⟩ := hl
        have dx' := da_hx tid lkI'
        have dlI' := da_fresh hbd hlIf'
        have dlR' := da_fresh hbd hlRf'
        rw [dhe hbd dlI dy, ex] at hc1
        obtain ⟨f0, rfl, hF0, hDf0⟩ := exp_solve' (dhc hbd hYn') dlI'.2
          (ne_of_fw (a := hx Test lkR) (by
            rw [fw_atomic dlI'.1, fw2 dlI dy]; simp [fresh_ne_hx hbd hlIf', fresh_ne_hx hbd hlIf])) hc1.symm
        rw [dhe hbd dlR' dx', ex] at hc2
        obtain ⟨e0, rfl, hE0, hDe0⟩ := exp_solve' (dhc hbd hXn) dlR.2
          (ne_of_fw (a := hx tid lkI') (by
            rw [fw_atomic dlR.1, fw2 dlR' dx']; simp [fresh_ne_hx hbd hlRf, fresh_ne_hx hbd hlRf'])) hc2
        have hf1 := fw_solve dlI' dlI dy hF0
        have he1 := fw_solve dlR dlR' dx' hE0
        have hy0 : 0 ≤ fw (dhFactors e0) (hx Test lkR) := by
          rw [he1]; simp [fresh_ne_hx hbd hlRf, fresh_ne_hx hbd hlRf']; split <;> omega
        have hx0 : 0 ≤ fw (dhFactors f0) (hx tid lkI') := by
          rw [hf1]; simp [fresh_ne_hx hbd hlIf, fresh_ne_hx hbd hlIf']; split <;> omega
        rw [dhe0 dy (mult0_ne_one dy hy0), dhe0 dx' (mult0_ne_one dx' hx0)] at hc3
        have hM3 := (node_inj hc3).2
        simp only [List.cons.injEq, true_and, and_true] at hM3
        by_cases hII : lkI' = lI
        · subst hII
          rw [mkMult_comm lkI' (hx Test lkR)] at hF0
          obtain rfl := normal_atom hDf0 dy (mkMult_cancel hF0)
          rw [mkMult_comm (hx Test lkR) (hx tid lkI')] at hM3
          obtain rfl := normal_atom hDe0 dx' (mkMult_cancel hM3)
          have hSid : ActionAt trP.erase j (LAction.user (Action.Sid tid ⟪pub "Init", B, A,
              node "exp" [pub "g", hx tid lkI'], node "exp" [pub "g", hx Test lkR]⟫)) :=
            ⟨rj, hrj, by rw [hacts']; simp [gxe hbd dx']⟩
          have hM' : ActionAt trP.erase i1 (LAction.user (Action.Match Test ⟪pub "Init", B, A,
              node "exp" [pub "g", hx tid lkI'], node "exp" [pub "g", hx Test lkR]⟫)) := by
            rw [← gxe hbd dy]; exact hM
          exact h1b ⟨tid, j, i1, _, ⟨hSid, hM'⟩, i, hi'⟩
        · by_cases hex : ∃ MS i3 i4 ms, ActionAt trP.erase i3 (LAction.user (Action.Sid MS ms)) ∧
              ActionAt trP.erase i4 (LAction.user (Action.Match Test ms))
          · obtain ⟨MS, i3, i4, ms, h3', h4⟩ := hex
            obtain ⟨l, hXe, -, -⟩ := hms MS i3 i4 ms h3' h4
            rw [gxe hbd (da_hx MS l)] at hXe
            have he0 := (node_inj hXe).2
            simp only [List.cons.injEq, true_and, and_true] at he0
            subst he0
            have := congrArg (fun r => fw (dhFactors r) lkI') hM3
            simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atomic dy.1,
              fw_atomic dx'.1, fw_atomic (da_hx MS l).1] at this
            rw [hf1] at this
            have n1 : hx MS l ≠ lkI' := fun e => fresh_ne_hx hbd hlIf' e.symm
            have n2 : hx Test lkR ≠ lkI' := fun e => fresh_ne_hx hbd hlIf' e.symm
            have n3 : hx tid lkI' ≠ lkI' := fun e => fresh_ne_hx hbd hlIf' e.symm
            simp [n1, n2, n3, Ne.symm hII] at this
          · have hnB : ¬∃ i5, ActionAt trP.erase i5 (LAction.user (Action.LtkRev B)) := fun hb => h3 ⟨hex, .inl hb⟩
            have n1 : hx Test lkR ≠ lI := fun e => fresh_ne_hx hbd hlIf e.symm
            have n2 : hx Test lkR ≠ lkI' := fun e => fresh_ne_hx hbd hlIf' e.symm
            refine pub_two_atoms hYp' (Ne.symm hII) (p := lI) (q := lkI') ?_ ?_ (ltk_nc hlI hnB) (ltk_nc hlI' hnB)
            · rw [hf1]; simp [n1, hII]
            · rw [hf1]; simp [n2, Ne.symm hII]
      · -- a responder: equal `(g^lI)^y` give the test session
        have hl := key_inj (by simp) hke'
        simp only [List.cons.injEq, and_true] at hl
        obtain ⟨hc1, -, -, -, -⟩ := hl
        rcases dh2 hbd dlI dy (da_fresh hbd hlIf') (da_hx tid lkR') hc1 with ⟨-, hyy⟩ | ⟨hly, -⟩
        · obtain ⟨rfl, -⟩ := hx_inj hyy
          exact h1a ⟨i, hi'⟩
        · exact absurd hly (fresh_ne_hx hbd hlIf)
    · have ht := hargs _ (List.mem_singleton.2 rfl)
      by_cases hex : ∃ MS i3 i4 ms, ActionAt trP.erase i3 (LAction.user (Action.Sid MS ms)) ∧
          ActionAt trP.erase i4 (LAction.user (Action.Match Test ms))
      · obtain ⟨MS, i3, i4, ms, h3', h4⟩ := hex
        obtain ⟨l, hXe, hlM, hMe⟩ := hms MS i3 i4 ms h3' h4
        have hc3 := comp_corrupt hk2 ht (X ^ₜ hx Test lkR) (by simp)
        rw [hXe] at hc3
        rcases dh_corrupt hbd dy (da_hx MS l) hc3 with hyc | hxc
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev he hlR hyc
          exact h2 ⟨MS, i3, i4, ms, ⟨h3', h4⟩, .inl ⟨a, b, ha, hb⟩⟩
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev hMe hlM hxc
          exact h2 ⟨MS, i3, i4, ms, ⟨h3', h4⟩, .inr ⟨a, b, ha, hb⟩⟩
      · have hc1 := comp_corrupt hk2 ht (gx lI ^ₜ hx Test lkR) (by simp)
        rcases dh_corrupt hbd dy dlI hc1 with hyc | hlc
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev he hlR hyc
          exact h3 ⟨hex, .inr ⟨a, b, ha, hb⟩⟩
        · exact h3 ⟨hex, .inl (ltk_rev hlI hlc)⟩

end NAXOS_eCK

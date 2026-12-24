/-
  Design document §16 (D70): `eCK_key_secrecy` of
  `examples/features/private_function_symbols/NAXOS_eCK_private.spthy` (the October 2012 NAXOS model
  with a private function symbol: `A`'s long-term key is `sk(A)`), proven with Bob DyLean's
  methodology, without hypotheses, as for `ake/dh/NAXOS_eCK.spthy` (`Distribution/examples/ake/dh/NAXOS_eCK/Proofs.lean`).

  The label of `sk(A)` is the protocol's label of a private symbol (`privLabel`): corrupt once
  `RevealLtk(A)` is logged. Every agent has a single long-term key, so the case of a responder with
  another key of the test's peer does not arise.
-/
import Distribution.examples.features.private_function_symbols.NAXOS_eCK_private.Theory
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

/-- **The `Sid` actions of a session are those of one rule instance**: an initiator's (of
    `Init_2`, which consumes the linear `Init_1` fact of its ephemeral key, stored once) or a
    responder's (of `Resp_1`, which generates its ephemeral key). -/
theorem sid_same_event (hd : TraceDisjoint Fact Action) {tr : ExecTrace} (hr : tr.Reachable transition)
    (hlin : Linear Action tr) {i i' : Nat} {s ms ms' : Bytes}
    (h : ActionAt tr i (LAction.user (Action.Sid s ms))) (h' : ActionAt tr i' (LAction.user (Action.Sid s ms'))) :
    i = i' := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  have key : ∀ x ms0, ActionAt (build es) x (.user (Action.Sid s ms0)) →
      (∃ pre σ hs, StepAt rules es pre Resp_1 σ hs ∧ x = pre.length + 1 ∧ s = freshValue (pre.length + 0) 32) ∨
      (∃ ri h0 pre0 σ0 hs0, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some h0 ∧
        StepAt rules es pre0 Init_1 σ0 hs0 ∧ h0 = pre0.length + Init_1.nFresh + 1 + 0 ∧ s = freshValue (pre0.length + 0) 32) := by
    intro x ms0 hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Init_1] at hact
    · simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Sid.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl2 : hs.length = 2 := by have := hstep.checks.1; simpa [Init_2] using this
      match hs, hl2 with
      | [h1, h2], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.Init_1 σ.ex σ.A σ.B)), h1)
          (by simp [Init_2])
        obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hst
        rcases mem_rules hstep0.mem with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [Init_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ =>
            simp only [List.getElem_cons_zero, Fact.Init_1.injEq] at hf
            refine .inr ⟨_, _, pre0, σ0, hs0, hri, by simp [Rule.instAt, mkInstance, Init_2, Prem.isLinear],
              hstep0, rfl, ?_⟩
            (rw [← hf.1]; try dsimp only [Init_1.X, Init_1.ex]; rw [freshVec_get _ _ 0 (by decide)])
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
        Action.Sid.injEq] at hact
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
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.RevealLtk A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "NAXOSLtk", tag := "", data := some A }

def ephLabel (s : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.RevealEphk s))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ephUsage : Usage := { type := "NAXOSEph", tag := "", data := none }

/-- The session `tid` accepted the key `k`. -/
def derived (tr : ExecTrace) (tid k : Bytes) : Prop := ∃ j, ActionAt tr j (LAction.user (Action.Accept tid k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {tid k : Bytes} (h : derived tr1 tid k) :
    derived tr2 tid k :=
  let ⟨j, h⟩ := h; ⟨j, actionAt_later hle h⟩

def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i, ActionAt tr i (LAction.user (Action.RevealSessk tid)) ∧ derived tr tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, hi, hd⟩ => ⟨tid, i, actionAt_later hle hi, derived_later hle hd⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ args := revLabel (node "h2" args)
  privLabel _ args := match args with
    | [A] => ltkLabel A
    | _ => Label.pub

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

/-- `A`'s long-term key `sk(A)`. -/
abbrev sk (A : Bytes) : Bytes := sk(A)

/-- The initiator's key `h2(<Y^lkI, (g^lR)^x, Y^x, I, R>)`. -/
abbrev keyI (Y lkI lR x I R : Bytes) : Bytes :=
  h2(⟪Y ^ₜ lkI, gx lR ^ₜ x, Y ^ₜ x, I, R⟫)

/-- The responder's key `h2(<(g^lI)^y, X^lkR, X^y, I, R>)`. -/
abbrev keyR (X lkR lI y I R : Bytes) : Bytes :=
  h2(⟪gx lI ^ₜ y, X ^ₜ lkR, X ^ₜ y, I, R⟫)

def ephOk (e : Bytes) (tr : ProofTrace) : Prop :=
  e.Invariant tr ∧ e.label tr = ephLabel e ∧ e.HasUsage ephUsage tr

/-- An initiator accepted. -/
def accI (s k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ I R Y, isPub I = true ∧ isPub R = true ∧
    ephOk s tr ∧ isFresh s = true ∧ IsNormal sig Y ∧ Y.Publishable tr ∧ k = keyI Y (sk I) (sk R) (hx s (sk I)) I R ∧
    acts = [LAction.user (Action.Accept s k),
      LAction.user (Action.Sid s ⟪I, R, gx (hx s (sk I)), Y, pub "Init"⟫)]

/-- A responder accepted. -/
def accR (s k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ R I X, isPub R = true ∧ isPub I = true ∧
    ephOk s tr ∧ isFresh s = true ∧ IsNormal sig X ∧ X.Publishable tr ∧ k = keyR X (sk R) (sk I) (hx s (sk R)) I R ∧
    acts = [LAction.user (Action.Accept s k),
      LAction.user (Action.Sid s ⟪R, I, gx (hx s (sk R)), X, pub "Resp"⟫)]

/-- A session's `Sid`: its own half-key is `g^h1(<s, sk(A)>)` for its agent `A`. -/
def sidOk (s ms : Bytes) (tr : ProofTrace) : Prop :=
  ((∃ I R Y, ms = ⟪I, R, gx (hx s (sk I)), Y, pub "Init"⟫ ∧ isPub I = true) ∨
    (∃ R I X, ms = ⟪R, I, gx (hx s (sk R)), X, pub "Resp"⟫ ∧ isPub R = true)) ∧
    ephOk s tr ∧ isFresh s = true

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Init_1 e I _ => isPub I = true ∧ ephOk e tr ∧ isFresh e = true
    | .Ephk s ek => ek = s ∧ ephOk s tr
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "h2" [x]) ∧ derived tr.erase tid k
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Init_1 e I R =>
      obtain ⟨hI, he', hef⟩ := h
      exact ⟨hI, lift3 hle he', hef⟩
    | Ephk s ek => obtain ⟨rfl, h⟩ := h; exact ⟨rfl, lift3 hle h⟩
    | Sessk tid k =>
      obtain ⟨hk, hx, hd⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, derived_later he hd⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Accept s k => accI s k acts tr ∨ accR s k acts tr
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

theorem esk (xs : List Bytes) : app sig "sk" xs = node "sk" xs := app_free sig_known rfl (by decide)

theorem shape_sk (xs : List Bytes) : shape "sk" xs = .priv "sk" xs := by
  rw [shape_of_not_reserved (by decide)]; rfl

/-- The label of `sk(A)`: corrupt once `RevealLtk(A)` is logged. -/
theorem sk_label {A : Bytes} {tr : ProofTrace} : (sk A).label tr = ltkLabel A := by
  show sk(A).label tr = ltkLabel A
  rw [esk, node_label]
  unfold labelRule
  rw [if_neg (by decide), shape_sk]
  rfl

theorem sk_Inv {A : Bytes} {tr : ProofTrace} (hA : isPub A = true) : (sk A).Invariant tr := by
  show sk(A).Invariant tr
  rw [esk]
  exact (node_Invariant _ _ _).2 ⟨by simp [(isPub_publishable hA tr).1], by rw [shape_sk]; trivial⟩

theorem da_sk (A : Bytes) : DA (sk A) := by
  show DA sk(A)
  rw [esk]; exact ⟨dhFactors_atom_of_not_dh (by decide), node_ne_one_of (by decide)⟩

theorem sk_ne_hx {A e l : Bytes} : sk A ≠ hx e l := by
  show sk(A) ≠ h1(⟪e, l⟫)
  rw [esk, eh1]; intro h; have := (node_inj h).1; simp at this

theorem sk_inj {A B : Bytes} (h : sk A = sk B) : A = B := by
  have h' : sk(A) = sk(B) := h
  rw [esk, esk] at h'; simpa using (node_inj h').2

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

theorem init1_ok (hbd : BytesDisjoint) : RuleInvF Init_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ _
  obtain ⟨hA, -⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, Init_1], ?_⟩
  intro tr' hle _ _
  have he : ephOk fr[0] tr' := lift3 hle (hfr 0 (by decide))
  have hef := (hpos 0 (by decide)).1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hA, he, hef⟩
    · exact ⟨rfl, he⟩
  · intro m hm
    simp only [Init_1, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd (da_hx _ _) (hx_Invariant he.1 (sk_Inv hA))⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hA, hB, hYn⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.ex σ.A σ.B))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, he, hef⟩ := h1
  have h3 := hprems (Prem.linear (LFact.In σ.Y)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h3
  have hxi := hx_Invariant he.1 (sk_Inv (tr := tr) hA)
  have hpki : (gx (sk σ.B)).Invariant tr := (gx_publishable hbd (da_sk _) (sk_Inv hB)).1
  have hk : (keyI σ.Y (sk σ.A) (sk σ.B) (hx σ.ex (sk σ.A)) σ.A σ.B).Invariant tr :=
    key_Invariant (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨exp_Inv h3.1 (sk_Inv hA), exp_Inv hpki hxi, exp_Inv h3.1 hxi, (isPub_publishable hA tr).1,
        (isPub_publishable hB tr).1⟩)
  have hacc : accI σ.ex (keyI σ.Y (sk σ.A) (sk σ.B) (hx σ.ex (sk σ.A)) σ.A σ.B)
      ((Init_2.actions σ fr).map LAction.user) tr :=
    ⟨hk, σ.A, σ.B, σ.Y, hA, hB, he, hef, hYn, h3, rfl, by simp [Init_2]⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl hacc
    · exact ⟨.inl ⟨σ.A, σ.B, σ.Y, rfl, hA⟩, he, hef⟩
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.Accept σ.ex (keyI σ.Y (sk σ.A) (sk σ.B)
    (hx σ.ex (sk σ.A)) σ.A σ.B)) (by simp only [Init_2]; exact List.mem_cons_self)
  refine ⟨?_, by simp [Init_2]⟩
  intro c hc
  simp only [Init_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh2 _⟩, j, hj⟩⟩

theorem resp1_ok (hbd : BytesDisjoint) : RuleInvF Resp_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨hXn, hB, hA⟩ := hwf
  have h3 := hprems (Prem.linear (LFact.In σ.X)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h3
  have he : ephOk fr[0] tr := hfr 0 (by decide)
  have hef := (hpos 0 (by decide)).1
  have hyi := hx_Invariant he.1 (sk_Inv (tr := tr) hB)
  have hpki : (gx (sk σ.A)).Invariant tr := (gx_publishable hbd (da_sk _) (sk_Inv hA)).1
  have hk : (keyR σ.X (sk σ.B) (sk σ.A) (hx fr[0] (sk σ.B)) σ.A σ.B).Invariant tr :=
    key_Invariant (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨exp_Inv hpki hyi, exp_Inv h3.1 (sk_Inv hB), exp_Inv h3.1 hyi, (isPub_publishable hA tr).1,
        (isPub_publishable hB tr).1⟩)
  have hacc : accR fr[0] (keyR σ.X (sk σ.B) (sk σ.A) (hx fr[0] (sk σ.B)) σ.A σ.B)
      ((Resp_1.actions σ fr).map LAction.user) tr :=
    ⟨hk, σ.B, σ.A, σ.X, hB, hA, he, hef, hXn, h3, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .inr hacc
    · exact ⟨.inr ⟨σ.B, σ.A, σ.X, rfl, hB⟩, he, hef⟩
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged ⟨_, hlog⟩ (a := Action.Accept fr[0] (keyR σ.X (sk σ.B) (sk σ.A)
    (hx fr[0] (sk σ.B)) σ.A σ.B)) (by simp only [Resp_1]; exact List.mem_cons_self)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨rfl, lift3 hle he⟩
    · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh2 _⟩, j, hj⟩
  · intro m hm
    simp only [Resp_1, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd (da_hx _ _) (hx_Invariant (lift3 hle he).1 (sk_Inv hB))⟩

theorem sessk_ok : RuleInv Sessk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sessk σ.s σ.k))) (by simp [Sessk_reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨x, hkx⟩, hd⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Sessk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Sessk_reveal], ?_⟩
  intro m hm
  simp only [Sessk_reveal, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.RevealSessk σ.s) (by simp [Sessk_reveal])
  have he := Trace.erase.mono tr tr' hle
  rw [hkx, node_label_kdf kdf_role kdf_nr]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  left
  show (revLabel (node "h2" [x])).IsCorrupt trL
  rw [← hkx]
  exact ⟨σ.s, i, actionAt_later hleL hi, derived_later hleL (derived_later he hd)⟩⟩

theorem ltk_ok : RuleInv Ltk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, Ltk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Ltk_reveal], ?_⟩
  intro m hm
  simp only [Ltk_reveal, List.mem_singleton] at hm
  subst hm
  refine ⟨sk_Inv hwf, ?_⟩
  rw [sk_label]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.RevealLtk σ.A) (by simp [Ltk_reveal])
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
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.RevealEphk σ.s) (by simp [Ephk_reveal])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, (init2_ok hbd).toF⟩
  · exact ⟨_, resp1_ok hbd⟩
  · exact ⟨_, sessk_ok.toF⟩
  · exact ⟨_, ltk_ok.toF⟩
  · exact ⟨_, ephk_ok.toF⟩

/-! ## The lemma -/

theorem eph_rev {trP : ProofTrace} {j : Nat} {e : Bytes} (he : ephOk e (trP.prefix j))
    (h : (e.label trP).IsCorrupt trP.erase) : ∃ r, ActionAt trP.erase r (LAction.user (Action.RevealEphk e)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ he.1), he.2.1] at h; exact h

theorem sk_rev {trP : ProofTrace} {A : Bytes} (h : ((sk A).label trP).IsCorrupt trP.erase) :
    ∃ r, ActionAt trP.erase r (LAction.user (Action.RevealLtk A)) := by
  rw [sk_label] at h; exact h

/-- A corrupt exponent `h1(<e, sk(A)>)`: `A`'s key and `e` are revealed. -/
theorem hx_rev {trP : ProofTrace} {j : Nat} {e A : Bytes} (he : ephOk e (trP.prefix j))
    (h : ((hx e (sk A)).label trP).IsCorrupt trP.erase) :
    (∃ r, ActionAt trP.erase r (LAction.user (Action.RevealLtk A))) ∧
      ∃ r, ActionAt trP.erase r (LAction.user (Action.RevealEphk e)) :=
  let ⟨h1, h2⟩ := hx_corrupt h; ⟨sk_rev h2, eph_rev he h1⟩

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
  intro tr h hlin _ i1 i2 i3 test A B k sent recvd role ⟨hi, hK, hS⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  refine Classical.byContradiction fun hno => ?_
  simp only [not_or] at hno
  obtain ⟨h1, h2, h3, h4⟩ := hno
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI test k ri.actions (trP.prefix i1) ∨ accR test k ri.actions (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨hk2, hkc⟩ := known_corrupt hinv hK
  rcases hev with ⟨-, I, R, Y, hI, hR, he, hef, hYn, hYp, rfl, hacts⟩ |
      ⟨-, R, I, X, hR, hI, he, hef, hXn, hXp, rfl, hacts⟩
  · -- the test session is an initiator: `A = I`, `B = R`, `x = h1(<test, sk(A)>)`
    have hown : ⟪A, B, sent, recvd, role⟫ = ⟪I, R, gx (hx test (sk I)), Y, pub "Init"⟫ := by
      obtain rfl := sid_same_event hdj h hlin hS (ms' := ⟪I, R, gx (hx test (sk I)), Y, pub "Init"⟫)
        ⟨ri, hri, by rw [hacts]; simp⟩
      obtain ⟨r3, hr3, hm3⟩ := hS
      obtain rfl := eventLoggedAt_unique hr3 hri
      rw [hacts] at hm3
      simpa using hm3
    obtain ⟨hA, hB, hs, hr, hro⟩ := tuple5_inj hown
    have hr' : Y = recvd := hr.symm
    subst hA hB hs hro hr'
    have dx := da_hx test (sk A)
    have dlR := da_sk B
    -- a matching session: a responder of `B` whose half-key is `Y`
    have hms : ∀ MS i3' mrole, ActionAt trP.erase i3' (LAction.user (Action.Sid MS
        ⟪B, A, Y, gx (hx test (sk A)), mrole⟫)) → ¬ mrole = pub "Init" →
        Y = gx (hx MS (sk B)) ∧ ephOk MS (trP.prefix i3') := by
      intro MS i3' mrole h3' hmr
      obtain ⟨r3, hr3, hm3⟩ := h3'
      have hsid : sidOk MS _ (trP.prefix i3') := Trace.eventInv_of_eventLoggedAt r3 i3' trP hinv hr3 _ hm3
      obtain ⟨hf, hMe, -⟩ := hsid
      rcases hf with ⟨I', R', Y', hf, -⟩ | ⟨R', I', X', hf, -⟩
      · exact absurd (tuple5_inj hf).2.2.2.2 hmr
      · obtain ⟨rfl, -, hY, -, -⟩ := tuple5_inj hf
        exact ⟨hY, hMe⟩
    simp only [keyI] at hkc hk2
    rw [eh2] at hkc hk2
    rcases kdf_corrupt kdf_role kdf_nr hkc with ⟨tid, i, hi', j, hj⟩ | hargs
    · -- a revealed session with the test's key
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accI tid _ rj.actions (trP.prefix j) ∨ accR tid _ rj.actions (trP.prefix j) :=
        Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      rcases hev' with ⟨-, I', R', Y', hI', hR', he', hef', hYn', hYp', hke', hacts'⟩ |
          ⟨-, R', I', X', hR', hI', he', hef', hXn', hXp', hke', hacts'⟩
      · -- an initiator: equal `(g^sk(B))^x` give the test session
        have hl := key_inj (by simp) hke'
        simp only [List.cons.injEq, and_true] at hl
        obtain ⟨-, hc2, -, -, -⟩ := hl
        rcases dh2 hbd dlR dx (da_sk R') (da_hx tid (sk I')) hc2 with ⟨-, hxx⟩ | ⟨hlx, -⟩
        · obtain ⟨rfl, -⟩ := hx_inj hxx
          exact h1 ⟨i, hi'⟩
        · exact absurd hlx sk_ne_hx
      · -- a responder: its received `X'` and its half-key are the test's
        have hl := key_inj (by simp) hke'
        simp only [List.cons.injEq, and_true] at hl
        obtain ⟨-, hc2, hc3, rfl, rfl⟩ := hl
        have dy' := da_hx tid (sk B)
        rw [dhe hbd dlR dx, ex] at hc2
        obtain ⟨e0, rfl, hM0, hDe0⟩ := exp_solve' (dhc hbd hXn') dlR.2
          (ne_of_fw (a := hx test (sk A)) (by
            rw [fw_atomic dlR.1, fw2 dlR dx]; simp [sk_ne_hx])) hc2.symm
        rw [mkMult_comm (sk B) (hx test (sk A))] at hM0
        obtain rfl := normal_atom hDe0 dx (mkMult_cancel hM0)
        rw [dhe0 dy' (mult_ne_one dx dy'), ex] at hc3
        obtain ⟨f0, rfl, hF0, hDf0⟩ := exp_solve' (dhc hbd hYn) dx.2
          (ne_of_fw (a := hx tid (sk B)) (by
            rw [fw_atomic dx.1, fw2 dx dy']; by_cases e : hx test (sk A) = hx tid (sk B) <;> simp [e])) hc3
        rw [mkMult_comm (hx test (sk A)) (hx tid (sk B))] at hF0
        obtain rfl := normal_atom hDf0 dy' (mkMult_cancel hF0)
        have hSid : ActionAt trP.erase j (LAction.user (Action.Sid tid ⟪B, A,
            node "exp" [pub "g", hx tid (sk B)], gx (hx test (sk A)), pub "Resp"⟫)) :=
          ⟨rj, hrj, by rw [hacts']; simp [gxe hbd dy', gxe hbd dx]⟩
        exact h3 ⟨tid, j, pub "Resp", ⟨hSid, resp_ne_init⟩, .inl ⟨i, hi'⟩⟩
    · -- all components are corrupt
      have ht := hargs _ (List.mem_singleton.2 rfl)
      by_cases hex : ∃ MS i3' mrole, ActionAt trP.erase i3' (LAction.user (Action.Sid MS
          ⟪B, A, Y, gx (hx test (sk A)), mrole⟫)) ∧ ¬ mrole = pub "Init"
      · obtain ⟨MS, i3', mrole, h3', hmr⟩ := hex
        obtain ⟨hYe, hMe⟩ := hms MS i3' mrole h3' hmr
        have hc3 := comp_corrupt hk2 ht (Y ^ₜ hx test (sk A)) (by simp)
        rw [hYe] at hc3
        rcases dh_corrupt hbd dx (da_hx MS (sk B)) hc3 with hxc | hyc
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev he hxc
          exact h2 ⟨a, b, ha, hb⟩
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev hMe hyc
          exact h3 ⟨MS, i3', mrole, ⟨h3', hmr⟩, .inr ⟨a, b, ha, hb⟩⟩
      · have hc2 := comp_corrupt hk2 ht (gx (sk B) ^ₜ hx test (sk A)) (by simp)
        rcases dh_corrupt hbd dx dlR hc2 with hxc | hlc
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev he hxc
          exact h2 ⟨a, b, ha, hb⟩
        · exact h4 ⟨hex, sk_rev hlc⟩
  · -- the test session is a responder: `A = R`, `B = I`, `y = h1(<test, sk(A)>)`
    have hown : ⟪A, B, sent, recvd, role⟫ = ⟪R, I, gx (hx test (sk R)), X, pub "Resp"⟫ := by
      obtain rfl := sid_same_event hdj h hlin hS (ms' := ⟪R, I, gx (hx test (sk R)), X, pub "Resp"⟫)
        ⟨ri, hri, by rw [hacts]; simp⟩
      obtain ⟨r3, hr3, hm3⟩ := hS
      obtain rfl := eventLoggedAt_unique hr3 hri
      rw [hacts] at hm3
      simpa using hm3
    obtain ⟨hA, hB, hs, hr, hro⟩ := tuple5_inj hown
    have hr' : X = recvd := hr.symm
    subst hA hB hs hro hr'
    have dy := da_hx test (sk A)
    have dlI := da_sk B
    -- a matching session: an initiator of `B` whose half-key is `X`
    have hms : ∀ MS i3' mrole, ActionAt trP.erase i3' (LAction.user (Action.Sid MS
        ⟪B, A, X, gx (hx test (sk A)), mrole⟫)) → ¬ mrole = pub "Resp" →
        X = gx (hx MS (sk B)) ∧ ephOk MS (trP.prefix i3') := by
      intro MS i3' mrole h3' hmr
      obtain ⟨r3, hr3, hm3⟩ := h3'
      have hsid : sidOk MS _ (trP.prefix i3') := Trace.eventInv_of_eventLoggedAt r3 i3' trP hinv hr3 _ hm3
      obtain ⟨hf, hMe, -⟩ := hsid
      rcases hf with ⟨I', R', Y', hf, -⟩ | ⟨R', I', X', hf, -⟩
      · obtain ⟨rfl, -, hX, -, -⟩ := tuple5_inj hf
        exact ⟨hX, hMe⟩
      · exact absurd (tuple5_inj hf).2.2.2.2 hmr
    simp only [keyR] at hkc hk2
    rw [eh2] at hkc hk2
    rcases kdf_corrupt kdf_role kdf_nr hkc with ⟨tid, i, hi', j, hj⟩ | hargs
    · obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accI tid _ rj.actions (trP.prefix j) ∨ accR tid _ rj.actions (trP.prefix j) :=
        Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      rcases hev' with ⟨-, I', R', Y', hI', hR', he', hef', hYn', hYp', hke', hacts'⟩ |
          ⟨-, R', I', X', hR', hI', he', hef', hXn', hXp', hke', hacts'⟩
      · -- an initiator: its received `Y'` and its half-key are the test's
        have hl := key_inj (by simp) hke'
        simp only [List.cons.injEq, and_true] at hl
        obtain ⟨hc1, hc2, hc3, rfl, rfl⟩ := hl
        have dx' := da_hx tid (sk B)
        have dlR := da_sk A
        rw [dhe hbd dlI dy, ex] at hc1
        obtain ⟨f0, rfl, hF0, hDf0⟩ := exp_solve' (dhc hbd hYn') dlI.2
          (ne_of_fw (a := hx test (sk A)) (by
            rw [fw_atomic dlI.1, fw2 dlI dy]; simp [sk_ne_hx])) hc1.symm
        rw [dhe hbd dlR dx', ex] at hc2
        obtain ⟨e0, rfl, hE0, hDe0⟩ := exp_solve' (dhc hbd hXn) dlR.2
          (ne_of_fw (a := hx tid (sk B)) (by
            rw [fw_atomic dlR.1, fw2 dlR dx']; simp [sk_ne_hx])) hc2
        rw [mkMult_comm (sk B) (hx test (sk A))] at hF0
        obtain rfl := normal_atom hDf0 dy (mkMult_cancel hF0)
        rw [mkMult_comm (sk A) (hx tid (sk B))] at hE0
        obtain rfl := normal_atom hDe0 dx' (mkMult_cancel hE0)
        have hSid : ActionAt trP.erase j (LAction.user (Action.Sid tid ⟪B, A,
            node "exp" [pub "g", hx tid (sk B)], gx (hx test (sk A)), pub "Init"⟫)) :=
          ⟨rj, hrj, by rw [hacts']; simp [gxe hbd dx', gxe hbd dy]⟩
        exact h3 ⟨tid, j, pub "Init", ⟨hSid, fun e => resp_ne_init e.symm⟩, .inl ⟨i, hi'⟩⟩
      · -- a responder: equal `(g^sk(B))^y` give the test session
        have hl := key_inj (by simp) hke'
        simp only [List.cons.injEq, and_true] at hl
        obtain ⟨hc1, -, -, -, -⟩ := hl
        rcases dh2 hbd dlI dy (da_sk I') (da_hx tid (sk R')) hc1 with ⟨-, hyy⟩ | ⟨hly, -⟩
        · obtain ⟨rfl, -⟩ := hx_inj hyy
          exact h1 ⟨i, hi'⟩
        · exact absurd hly sk_ne_hx
    · have ht := hargs _ (List.mem_singleton.2 rfl)
      by_cases hex : ∃ MS i3' mrole, ActionAt trP.erase i3' (LAction.user (Action.Sid MS
          ⟪B, A, X, gx (hx test (sk A)), mrole⟫)) ∧ ¬ mrole = pub "Resp"
      · obtain ⟨MS, i3', mrole, h3', hmr⟩ := hex
        obtain ⟨hXe, hMe⟩ := hms MS i3' mrole h3' hmr
        have hc3 := comp_corrupt hk2 ht (X ^ₜ hx test (sk A)) (by simp)
        rw [hXe] at hc3
        rcases dh_corrupt hbd dy (da_hx MS (sk B)) hc3 with hyc | hxc
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev he hyc
          exact h2 ⟨a, b, ha, hb⟩
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev hMe hxc
          exact h3 ⟨MS, i3', mrole, ⟨h3', hmr⟩, .inr ⟨a, b, ha, hb⟩⟩
      · have hc1 := comp_corrupt hk2 ht (gx (sk B) ^ₜ hx test (sk A)) (by simp)
        rcases dh_corrupt hbd dy dlI hc1 with hyc | hlc
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx_rev he hyc
          exact h2 ⟨a, b, ha, hb⟩
        · exact h4 ⟨hex, sk_rev hlc⟩

end NAXOS_eCK

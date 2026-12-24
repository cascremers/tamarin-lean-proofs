/-
  Design document §16 (D66, D67): `KI_Perfect_Forward_Secrecy_I` and `KI_Perfect_Forward_Secrecy_R`
  of `examples/csf12/STS_MAC_fix1.spthy` (Station-to-Station, MAC variant, fixed with a
  proof-of-possession check at key registration; the signatures carry no names or tags), proven
  with Bob DyLean's methodology.

  The labels, usages and predicates:
  * honest long-term keys are secret, with usage `ltkUsage A`; a key that the attacker registers
    for `E` is public, and `Corrupt(E)` is logged;
  * an initiator's exponent is secret, with usage `ekIUsage I R`; a responder's with usage
    `ekRUsage I R X`, which records the half-key `X` it received, generated before it (D67);
  * the signature predicate of an honest key: the signed pair starts with `g^e` for a secret
    exponent `e`;
  * the MAC predicate: `mac(k, sign(<g^e, B>, sk))` is made by the session with exponent `e`, whose
    key material `k` is `B^e`: a responder, or an initiator that accepted `B`; `KDF` is a key
    derivation whose label is corrupt also once a session that accepted the key revealed it.
  The test's peer is honest, so its half-key is `g^e` for a secret `e`, and the key material
  `g^(e*t)` is secret: the MAC the test checked was made by the session of `e`, and so was the
  MAC of any session with the same key material. Two sessions with the same key have the same two
  exponents; their usages tell initiators from responders and name their agents. What is left is a
  reflection: for the initiator, two initiators that accepted each other's half-key, each after the
  other (one acceptance per exponent, from `Linear`, D66); for the responder, a responder that
  received its own half-key, generated before itself (D67).

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` (design document §17, item 2); `TraceDisjoint` (§17, item 1) for the
  initiator's lemma.
-/
import Distribution.examples.csf12.STS_MAC_fix1.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace STS_MAC_fix1

#tamarin_proof_traces roles [("mac", Tamarin.Role.mac), ("KDF", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## One acceptance per initiator's exponent (D66) -/

/-- **An initiator's exponent is accepted once**: `Init_2` consumes the linear `Init_1` fact of its
    exponent, stored once, by the step of `Init_1` that generated it. -/
theorem acceptedI_same_event (hd : TraceDisjoint Fact Action) {tr : ExecTrace} (hr : tr.Reachable transition)
    (hlin : Linear Action tr) {i i' : Nat} {x I R a b k I' R' a' b' k' : Bytes}
    (h : ActionAt tr i (LAction.user (Action.AcceptedI x I R a b k)))
    (h' : ActionAt tr i' (LAction.user (Action.AcceptedI x I' R' a' b' k'))) : i = i' := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  have key : ∀ y I0 R0 a0 b0 k0, ActionAt (build es) y (.user (Action.AcceptedI x I0 R0 a0 b0 k0)) →
      ∃ ri h0 pre0 σ0 hs0, es[y]? = some (.ev ri) ∧ ri.linear[0]? = some h0 ∧
        StepAt rules es pre0 Init_1 σ0 hs0 ∧ h0 = pre0.length + Init_1.nFresh + 1 + 0 ∧ x = freshValue (pre0.length + 0) 32 := by
    intro y I0 R0 a0 b0 k0 hy
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es y _).1 hy
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Register_pk_normal] at hact
    · simp [Register_pk_evil] at hact
    · simp [Init_1] at hact
    · simp only [Init_2, List.mem_singleton, Action.AcceptedI.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl3 : hs.length = 3 := by have := hstep.checks.1; simpa [Init_2] using this
      match hs, hl3 with
      | [h1, h2, h3], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.Init_1 σ.I σ.R σ.ltkI σ.ekI)), h1) (by simp [Init_2])
        obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hst
        rcases mem_rules hstep0.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [Register_pk_normal, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
          | 1, _ => simp at hf
        · simp only [Register_pk_evil, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
          | 1, _ => simp at hf
        · simp only [Init_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ =>
            simp only [List.getElem_cons_zero, Fact.Init_1.injEq] at hf
            refine ⟨_, _, pre0, σ0, hs0, hri, by simp [Rule.instAt, mkInstance, Init_2, Prem.isLinear],
              hstep0, rfl, ?_⟩
            (rw [← hf.2.2.2]; try dsimp only [Init_1.ekI, Init_1.epkI]; rw [freshVec_get _ _ 0 (by decide)])
        · simp [Init_2] at hc hf
        · simp only [Resp_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
        · simp [Resp_2] at hc hf
        · simp [Sessionkey_Reveal] at hc
    · simp [Resp_1] at hact
    · simp [Resp_2] at hact
    · simp [Sessionkey_Reveal] at hact
  obtain ⟨ri, h0, pre0, σ0, hs0, hri, hlin0, hst0, rfl, hs1⟩ := key i I R a b k h
  obtain ⟨ri', h0', pre0', σ0', hs0', hri', hlin0', hst0', rfl, hs1'⟩ := key i' I' R' a' b' k' h'
  obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hst0' (by decide) (by decide) (hs1.symm.trans hs1')
  rw [hp] at hlin0
  exact (hl i i' 0 0 _ ri ri' hri hri' hlin0 hlin0').1

/-! ## Labels, usages and the messages -/

def ltkUsage (A : Bytes) : Usage := { type := "STSLtk", tag := "", data := some A }
def ekIUsage (I R : Bytes) : Usage := { type := "STSekI", tag := "", data := some (node "pair" [I, R]) }
def ekRUsage (I R X : Bytes) : Usage :=
  { type := "STSekR", tag := "", data := some (node "pair" [I, node "pair" [R, X]]) }

/-- The session `tid` accepted the key `k`. -/
def derived (tr : ExecTrace) (tid k : Bytes) : Prop :=
  ∃ j I R a b, ActionAt tr j (LAction.user (Action.AcceptedI tid I R a b k)) ∨
    ActionAt tr j (LAction.user (Action.AcceptedR tid I R a b k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {tid k : Bytes} (h : derived tr1 tid k) :
    derived tr2 tid k :=
  let ⟨j, I, R, a, b, h⟩ := h; ⟨j, I, R, a, b, h.imp (actionAt_later hle) (actionAt_later hle)⟩

/-- Corrupt once a session that accepted the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧ derived tr tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, hi, hd⟩ => ⟨tid, i, actionAt_later hle hi, derived_later hle hd⟩

/-- A responder's exponent `y`, a fresh value generated after the fresh value of the half-key `X`
    it received (D67). -/
def early (X y : Bytes) : Prop := ∃ ty, y = freshAt ty ∧ ∀ t, X = node "exp" [pub "g", freshAt t] → t ≤ ty

section Forms

variable [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]

/-- An honest exponent: secret, with usage `u`. -/
def ephOk (u : Usage) (x : Bytes) (tr : ProofTrace) : Prop :=
  x.WellFormed tr ∧ x.label tr = Label.secret ∧ x.HasUsage u tr

/-- A long-term key of `A`: honest, or `A` is corrupt and the key public. -/
def ltkOf (l A : Bytes) (tr : ProofTrace) : Prop :=
  l.WellFormed tr ∧ ((l.label tr = Label.secret ∧ l.HasUsage (ltkUsage A) tr) ∨
    ((l.label tr).CanFlow Label.pub tr.erase ∧ ∃ r, ActionAt tr.erase r (LAction.user (Action.Corrupt A))))

/-- What a MAC under `B^e` of a signature `sign(<g^e, B>, sk)` tells: the session with exponent `e`
    made it, a responder that received `B`, or an initiator that accepted `B`. -/
def macFrom (e B sk : Bytes) (tr : ProofTrace) : Prop :=
  (∃ I R, ephOk (ekRUsage I R B) e tr ∧ ltkOf sk R tr ∧ early B e) ∨
  (∃ I R j, ephOk (ekIUsage I R) e tr ∧ ltkOf sk I tr ∧
    ActionAt tr.erase j (LAction.user (Action.AcceptedI e I R (pub "g" ^ₜ e) B
      KDF(B ^ₜ e))))

/-- The MAC predicate: `mac(k, sign(<g^e, B>, sk))` with `k = B^e`, made by the session of `e`. -/
def macOk (k m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ e B sk, m = node "sign" [⟪pub "g" ^ₜ e, B⟫, sk] ∧ k = B ^ₜ e ∧
    macFrom e B sk tr

/-- The signature predicate: the signed pair starts with `g^e` for a secret fresh `e`. -/
def sigOk (m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ e B, m = ⟪pub "g" ^ₜ e, B⟫ ∧ e.WellFormed tr ∧ e.label tr = Label.secret ∧
    isFresh e = true

end Forms

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := ∀ A, u = ltkUsage A → sigOk m tr
  commit _ := False
  hashPred _ _ := False
  macPred k m tr := macOk k m tr
  kdfLabel _ args := revLabel (node "KDF" args)

section Later

variable [Bytes.Invariants.Def] [Bytes.WellFormed.mono.Proof] [Bytes.usage.mono.Proof] [Bytes.label.mono.Proof]

theorem ephOk_later {u : Usage} {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ephOk u x tr1) :
    ephOk u x tr2 :=
  ⟨Bytes.WellFormed.mono _ _ _ hle h.1, by rw [← Bytes.label.mono x tr1 tr2 hle h.1]; exact h.2.1,
    Bytes.HasUsage.mono _ _ _ _ h.1 hle h.2.2⟩

theorem ltkOf_later {l A : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ltkOf l A tr1) : ltkOf l A tr2 := by
  obtain ⟨hw, h⟩ := h
  have he := Trace.erase.mono tr1 tr2 hle
  refine ⟨Bytes.WellFormed.mono _ _ _ hle hw, ?_⟩
  rw [← Bytes.label.mono l tr1 tr2 hle hw]
  rcases h with ⟨hl, hu⟩ | ⟨hc, r, hr⟩
  · exact .inl ⟨hl, Bytes.HasUsage.mono _ _ _ _ hw hle hu⟩
  · exact .inr ⟨Label.CanFlow.mono _ _ _ _ he hc, r, actionAt_later he hr⟩

theorem macFrom_later {e B sk : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : macFrom e B sk tr1) :
    macFrom e B sk tr2 := by
  rcases h with ⟨I, R, he, hl, hea⟩ | ⟨I, R, j, he, hl, hj⟩
  · exact .inl ⟨I, R, ephOk_later hle he, ltkOf_later hle hl, hea⟩
  · exact .inr ⟨I, R, j, ephOk_later hle he, ltkOf_later hle hl, actionAt_later (Trace.erase.mono _ _ hle) hj⟩

end Later

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h A hA
    obtain ⟨e, B, hm, hw, hl, hf⟩ := h A hA
    exact ⟨e, B, hm, Bytes.WellFormed.mono _ _ _ hle hw, by rw [← Bytes.label.mono e tr1 tr2 hle hw]; exact hl, hf⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ k m tr1 tr2 _ _ hle ⟨e, B, sk, hm, hk, hf⟩
    exact ⟨e, B, sk, hm, hk, macFrom_later hle hf⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- An initiator accepted `k = KDF(Y^x)`, after checking the signature `sign(<Y, g^x>, l)` of a
    key `l` of its peer `R` and its MAC under `Y^x`. -/
def accI (x I R hki Y k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ hki = pub "g" ^ₜ x ∧ k = KDF(Y ^ₜ x) ∧
    ephOk (ekIUsage I R) x tr ∧ isFresh x = true ∧ ∃ l, ltkOf l R tr ∧
    ((∃ r, ActionAt tr.erase r (LAction.user (Action.Corrupt R))) ∨ sigOk ⟪Y, hki⟫ tr) ∧
    (macOk (Y ^ₜ x) (node "sign" [⟪Y, hki⟫, l]) tr ∨ (Y ^ₜ x).Publishable tr)

/-- A responder accepted `k = KDF(X^y)`, after checking the signature `sign(<X, g^y>, l)` of a
    key `l` of its peer `I` and its MAC under `X^y`. -/
def accR (y I R X hkr k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ hkr = pub "g" ^ₜ y ∧ k = KDF(X ^ₜ y) ∧
    ephOk (ekRUsage I R X) y tr ∧ isFresh y = true ∧ early X y ∧ ∃ l, ltkOf l I tr ∧
    ((∃ r, ActionAt tr.erase r (LAction.user (Action.Corrupt I))) ∨ sigOk ⟪X, hkr⟫ tr) ∧
    (macOk (X ^ₜ y) (node "sign" [⟪X, hkr⟫, l]) tr ∨ (X ^ₜ y).Publishable tr)

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => l.Invariant tr ∧ ltkOf l A tr
    | .Pk A p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ ltkOf l A tr
    | .Init_1 I R l x => (l.Invariant tr ∧ ltkOf l I tr) ∧ x.Invariant tr ∧ ephOk (ekIUsage I R) x tr ∧
        isFresh x = true
    | .Resp_1 I R l y X => (l.Invariant tr ∧ ltkOf l R tr) ∧ X.Publishable tr ∧ y.Invariant tr ∧
        ephOk (ekRUsage I R X) y tr ∧ isFresh y = true ∧ early X y
    | .SessionKey tid _ _ k => k.Invariant tr ∧ (∃ km, k = node "KDF" [km]) ∧ derived tr.erase tid k
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A l => exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, ltkOf_later hle h.2⟩
    | Pk A p =>
      obtain ⟨l, rfl, hl, ho⟩ := h
      exact ⟨l, rfl, Bytes.Invariant.mono_fast _ _ _ hle hl, ltkOf_later hle ho⟩
    | Init_1 I R l x =>
      obtain ⟨⟨hl, ho⟩, hx, he', hf⟩ := h
      exact ⟨⟨Bytes.Invariant.mono_fast _ _ _ hle hl, ltkOf_later hle ho⟩, Bytes.Invariant.mono_fast _ _ _ hle hx,
        ephOk_later hle he', hf⟩
    | Resp_1 I R l y X =>
      obtain ⟨⟨hl, ho⟩, hX, hy, he', hf, hea⟩ := h
      exact ⟨⟨Bytes.Invariant.mono_fast _ _ _ hle hl, ltkOf_later hle ho⟩, Bytes.Publishable.mono_fast _ _ _ hle hX,
        Bytes.Invariant.mono_fast _ _ _ hle hy, ephOk_later hle he', hf, hea⟩
    | SessionKey tid I R k =>
      obtain ⟨hk, hkm, hd⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hkm, derived_later he hd⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .AcceptedI x I R hki hkr k => accI x I R hki hkr k tr
    | .AcceptedR y I R X hkr k => accR y I R X hkr k tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages and Diffie-Hellman values -/

theorem es (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)
theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem em (xs : List Bytes) : app sig "mac" xs = node "mac" xs := app_free sig_known rfl (by decide)
theorem ek (xs : List Bytes) : app sig "KDF" xs = node "KDF" xs := app_free sig_known rfl (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e

theorem mac_role : AppRoles.role "mac" = some .mac := rfl
theorem kdf_role : AppRoles.role "KDF" = some .kdf := rfl
theorem mac_nr : "mac" ∉ reserved := by decide
theorem kdf_nr : "KDF" ∉ reserved := by decide

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

theorem ekIUsage_inj {I R I' R' : Bytes} (h : ekIUsage I R = ekIUsage I' R') : I = I' ∧ R = R' := by
  simp only [ekIUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have := (node_inj h).2
  simpa using this

theorem ekRUsage_inj {I R X I' R' X' : Bytes} (h : ekRUsage I R X = ekRUsage I' R' X') :
    I = I' ∧ R = R' ∧ X = X' := by
  simp only [ekRUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := (node_inj h1.2).2
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨h1.1, h2.1, h2.2⟩

theorem ekIR_ne {I R I' R' X : Bytes} : ekIUsage I R ≠ ekRUsage I' R' X := by simp [ekIUsage, ekRUsage]
theorem ekI_ne {I R : Bytes} : ekIUsage I R ≠ Usage.nothing := by simp [ekIUsage, Usage.nothing]
theorem ekR_ne {I R X : Bytes} : ekRUsage I R X ≠ Usage.nothing := by simp [ekRUsage, Usage.nothing]

theorem ephOk_usage {u : Usage} {x : Bytes} {tr : ProofTrace} (h : ephOk u x tr) : x.usage tr = u := by
  rcases h.2.2 with h' | h'
  · exact h'
  · rw [h.2.1] at h'; exact (secret_not_pub h').elim

theorem gx_eq (hbd : BytesDisjoint) {x : Bytes} (hx : x.view? AppF = none) :
    pub "g" ^ₜ x = node "exp" [pub "g", x] := by
  rw [ex]; exact mkExp_atom (hbd.app_lit _) (ne_one_of_view hx)

theorem gx_publishable (hbd : BytesDisjoint) {x : Bytes} {tr : ProofTrace} (hxi : x.Invariant tr)
    (hxv : x.view? AppF = none) : (pub "g" ^ₜ x).Publishable tr := by
  rw [gx_eq hbd hxv]
  exact exp_atom_publishable (pub_publishable "g" tr) hxi (dhFactors_of_none hxv)

theorem gx_inj (hbd : BytesDisjoint) {x x' : Bytes} (hx : x.view? AppF = none) (hx' : x'.view? AppF = none)
    (h : pub "g" ^ₜ x = pub "g" ^ₜ x') : x = x' := by
  rw [gx_eq hbd hx, gx_eq hbd hx'] at h
  have := (node_inj h).2
  simp only [List.cons.injEq, and_true, true_and] at this
  exact this

theorem dhOf_eq (hbd : BytesDisjoint) {a b : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none) :
    (pub "g" ^ₜ a) ^ₜ b = node "exp" [pub "g", mkMult [a, b]] := by
  obtain ⟨x, y, hM⟩ := mult_node_of_atoms ha hb
  rw [gx_eq hbd ha, ex, mkExp_exp (ne_one_of_view hb) (by rw [hM]; exact node_ne_one_of (by decide))]

/-- **Two key materials of atoms are equal only with the same exponents.** -/
theorem dh2 (hbd : BytesDisjoint) {a b c d : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none)
    (hc : c.view? AppF = none) (hd : d.view? AppF = none)
    (h : (pub "g" ^ₜ a) ^ₜ b = (pub "g" ^ₜ c) ^ₜ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [dhOf_eq hbd ha hb, dhOf_eq hbd hc hd] at h
  have hM := (node_inj h).2
  simp only [List.cons.injEq, true_and, and_true] at hM
  have hf := congrArg (fun r => fw (dhFactors r) a) hM
  simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atom ha,
    fw_atom hb, fw_atom hc, fw_atom hd] at hf
  have cancel : ∀ {p q : Bytes}, p.view? AppF = none → q.view? AppF = none → mkMult [p] = mkMult [q] → p = q :=
    fun hp hq h' => by rwa [mkMult_atom (dhFactors_of_none hp), mkMult_atom (dhFactors_of_none hq)] at h'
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
theorem dh_corrupt (hbd : BytesDisjoint) {x y : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (hx : x.view? AppF = none) (hy : y.view? AppF = none)
    (h : (((pub "g" ^ₜ y) ^ₜ x).label tr).IsCorrupt trL) :
    (x.label tr).IsCorrupt trL ∨ (y.label tr).IsCorrupt trL := by
  rw [dhOf_eq hbd hy hx] at h
  exact exp_mult_corrupt (dhFactors_of_none hx) (dhFactors_of_none hy) h

/-- A received signature of a key: its predicate, or a public key. -/
theorem recv_sig {m l A : Bytes} {tr : ProofTrace} (h : (node "sign" [m, l]).Publishable tr) (hl : ltkOf l A tr) :
    (∃ r, ActionAt tr.erase r (LAction.user (Action.Corrupt A))) ∨ sigOk m tr := by
  obtain ⟨-, hl⟩ := hl
  rcases hl with ⟨hls, hu⟩ | ⟨-, hc⟩
  · rcases sign_inv h with hp | hk
    · rcases hu with hu | hu
      · rw [hu] at hp; exact .inr (hp A rfl)
      · rw [hls] at hu; exact (secret_not_pub hu).elim
    · have := hk.2; rw [hls] at this; exact (secret_not_pub this).elim
  · exact .inl hc

/-- A signature by a key of `A`: publishable. -/
theorem sign_ok {m l A : Bytes} {tr : ProofTrace} (hm : m.Invariant tr) (hli : l.Invariant tr) (hl : ltkOf l A tr)
    (hs : sigOk m tr) : (node "sign" [m, l]).Publishable tr := by
  refine sign_publishable hm hli ?_
  obtain ⟨-, hl⟩ := hl
  rcases hl with ⟨-, hu⟩ | ⟨hc, -⟩
  · rcases hu with hu | hu
    · left; rw [hu]; intro B _; exact hs
    · right; exact ⟨hli, hu⟩
  · right; exact ⟨hli, hc⟩

/-! ## The rules keep the invariant -/

theorem normal_ok : RuleInv Register_pk_normal (fun σ _ => (fun _ => Label.secret, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk_normal, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  have hl : ltkOf fr[0] σ.A tr' := ⟨Bytes.wellFormed_of_invariant _ _ h0.1, .inl ⟨h0.2.1, h0.2.2⟩⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk_normal, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h0.1, hl⟩
    · exact ⟨fr[0], ep _, h0.1, hl⟩
  · intro m hm
    simp only [Register_pk_normal, List.mem_singleton] at hm
    subst hm
    rw [ep]; exact pk_publishable h0.1⟩

theorem evil_ok : RuleInv Register_pk_evil (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In σ.ltk)) (by simp [Register_pk_evil])
  simp only [Prem.fact, stateInv_In] at h1
  refine ⟨by simp [eventInv_mkInstance, Register_pk_evil, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  obtain ⟨r, hr⟩ := actionAt_of_logged hlog (a := Action.Corrupt σ.E) (by simp [Register_pk_evil])
  have h1' := Bytes.Publishable.mono_fast _ _ _ hle h1
  have hl : ltkOf σ.ltk σ.E tr' := ⟨Bytes.wellFormed_of_invariant _ _ h1'.1, .inr ⟨h1'.2, r, hr⟩⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk_evil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h1'.1, hl⟩
    · exact ⟨σ.ltk, ep _, h1'.1, hl⟩
  · intro m hm
    simp only [Register_pk_evil, List.mem_singleton] at hm
    subst hm
    rw [ep]; exact pk_publishable h1'.1⟩

theorem init1_ok (hbd : BytesDisjoint) :
    RuleInvF Init_1 (fun σ _ => (fun _ => Label.secret, ekIUsage σ.I σ.R)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨hI, -, hR⟩ := hwf
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.ltkI))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at hp
  refine ⟨by simp [eventInv_mkInstance, Init_1], ?_⟩
  intro tr' hle _ _
  have hx := lift3 hle (hfr 0 (by decide))
  have hxf := (hpos 0 (by decide)).1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_singleton] at hc
    subst hc
    exact ⟨⟨Bytes.Invariant.mono_fast _ _ _ hle hp.1, ltkOf_later hle hp.2⟩, hx.1,
      ⟨Bytes.wellFormed_of_invariant _ _ hx.1, hx.2.1, hx.2.2⟩, hxf⟩
  · intro o ho
    simp only [Init_1, List.mem_singleton] at ho
    subst ho
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hI tr', isPub_publishable hR tr', gx_publishable hbd hx.1 (view_of_fresh hbd hxf)⟩⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨hI, hR, -, -, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.I σ.R σ.ltkI σ.ekI))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨⟨hli, hlo⟩, hxi, hx, hxf⟩ := h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R pk(σ.ltkR)))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user, ep] at h2
  obtain ⟨l, hpk, hri, hro⟩ := h2
  have hl : σ.ltkR = l := by have := (node_inj hpk).2; simpa using this
  subst hl
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.R, σ.I, σ.Y,
    sign(⟪σ.Y, pub "g" ^ₜ (σ.ekI)⟫, σ.ltkR),
    mac((σ.Y) ^ₜ (σ.ekI), sign(⟪σ.Y, pub "g" ^ₜ (σ.ekI)⟫, σ.ltkR))⟫))
    (by simp [Init_2])
  simp only [Prem.fact, stateInv_In, es, em] at h3
  have hargs := tuple_args_publishable sig_known rfl h3 (by simp)
  have hY := hargs σ.Y (by simp)
  have hsig := recv_sig (hargs (node "sign" [⟪σ.Y, pub "g" ^ₜ (σ.ekI)⟫, σ.ltkR]) (by simp)) hro
  have hmac := mac_inv mac_role mac_nr (hargs (node "mac" [(σ.Y) ^ₜ (σ.ekI),
    node "sign" [⟪σ.Y, pub "g" ^ₜ (σ.ekI)⟫, σ.ltkR]]) (by simp))
  have hxv := view_of_fresh hbd hxf
  have hkm : ((σ.Y) ^ₜ (σ.ekI)).Invariant tr := by rw [ex]; exact mkExp_Invariant hY.1 hxi
  have hk : KDF((σ.Y) ^ₜ (σ.ekI)).Invariant tr := by
    rw [ek]; exact (node_Invariant_kdf kdf_role kdf_nr _ tr).2 (by simpa using hkm)
  have hacc : accI σ.ekI σ.I σ.R (pub "g" ^ₜ (σ.ekI)) σ.Y
      KDF((σ.Y) ^ₜ (σ.ekI)) tr :=
    ⟨hk, rfl, rfl, hx, hxf, σ.ltkR, hro, hsig, hmac⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_singleton] at ha
    subst ha
    exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.AcceptedI σ.ekI σ.I σ.R (pub "g" ^ₜ (σ.ekI))
    σ.Y KDF((σ.Y) ^ₜ (σ.ekI))) (by simp [Init_2])
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_2, List.mem_singleton] at hc
    subst hc
    exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, ek _⟩, j, _, _, _, _, .inl hj⟩
  · intro o ho
    simp only [Init_2, List.mem_singleton] at ho
    subst ho
    have hIp := isPub_publishable hI tr'
    have hRp := isPub_publishable hR tr'
    have hx' := ephOk_later hle hx
    have hgx := gx_publishable hbd (Bytes.Invariant.mono_fast _ _ _ hle hxi) hxv
    have hY' := Bytes.Publishable.mono_fast _ _ _ hle hY
    have hm : ⟪pub "g" ^ₜ (σ.ekI), σ.Y⟫.Invariant tr' :=
      tuple_Invariant sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hgx.1, hY'.1⟩)
    have hlo' := ltkOf_later hle hlo
    have hs : (node "sign" [⟪pub "g" ^ₜ (σ.ekI), σ.Y⟫, σ.ltkI]).Publishable tr' :=
      sign_ok hm (Bytes.Invariant.mono_fast _ _ _ hle hli) hlo' ⟨σ.ekI, σ.Y, rfl, hx'.1, hx'.2.1, hxf⟩
    (try dsimp only [Init_2.epkI, Init_2.key, Init_2.keymat, Init_2.sigI, Init_2.sigR]; rw [es, em])
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hIp, hRp, hs, mac_publishable mac_role mac_nr (Bytes.Invariant.mono_fast _ _ _ hle hkm) hs.1
      (.inl ⟨σ.ekI, σ.Y, σ.ltkI, rfl, rfl, .inr ⟨σ.I, σ.R, j, hx', hlo', hj⟩⟩)⟩⟩

theorem resp1_ok (hbd : BytesDisjoint) :
    RuleInvF Resp_1 (fun σ _ => (fun _ => Label.secret, ekRUsage σ.I σ.R σ.X)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨hR, -, hI, -⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.ltkR))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.I, σ.R, σ.X⟫)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h2
  have hX := tuple_args_publishable sig_known rfl h2 (by simp) σ.X (by simp)
  obtain ⟨hyf, hyt⟩ := hpos 0 (by decide)
  -- the half-key `X` received is older than `y`
  have hearly : early σ.X fr[0] := by
    refine ⟨_, hyt, fun t ht => ?_⟩
    have hw := Bytes.wellFormed_of_invariant _ _ hX.1
    rw [ht, node_WellFormed] at hw
    have := freshAt_wellFormed (hw (freshAt t) (by simp))
    simp only [Resp_1]
    omega
  refine ⟨by simp [eventInv_mkInstance, Resp_1], ?_⟩
  intro tr' hle _ _
  have hy := lift3 hle (hfr 0 (by decide))
  have hy' : ephOk (ekRUsage σ.I σ.R σ.X) fr[0] tr' := ⟨Bytes.wellFormed_of_invariant _ _ hy.1, hy.2.1, hy.2.2⟩
  have hyv := view_of_fresh hbd hyf
  have hX' := Bytes.Publishable.mono_fast _ _ _ hle hX
  have hlo := ltkOf_later hle h1.2
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_1, List.mem_singleton] at hc
    subst hc
    exact ⟨⟨Bytes.Invariant.mono_fast _ _ _ hle h1.1, hlo⟩, hX', hy.1, hy', hyf, hearly⟩
  · intro o ho
    simp only [Resp_1, List.mem_singleton] at ho
    subst ho
    have hIp := isPub_publishable hI tr'
    have hRp := isPub_publishable hR tr'
    have hgy := gx_publishable hbd hy.1 hyv
    have hm : ⟪pub "g" ^ₜ (fr[0]), σ.X⟫.Invariant tr' :=
      tuple_Invariant sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hgy.1, hX'.1⟩)
    have hs : (node "sign" [⟪pub "g" ^ₜ (fr[0]), σ.X⟫, σ.ltkR]).Publishable tr' :=
      sign_ok hm (Bytes.Invariant.mono_fast _ _ _ hle h1.1) hlo ⟨fr[0], σ.X, rfl, hy'.1, hy'.2.1, hyf⟩
    have hkm : ((σ.X) ^ₜ (fr[0])).Invariant tr' := by rw [ex]; exact mkExp_Invariant hX'.1 hy.1
    (try dsimp only [Resp_1.ekR, Resp_1.epkR, Resp_1.keymat, Resp_1.sigR]; rw [es, em])
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hRp, hIp, hgy, hs, mac_publishable mac_role mac_nr hkm hs.1
      (.inl ⟨fr[0], σ.X, σ.ltkR, rfl, rfl, .inl ⟨σ.I, σ.R, hy', hlo, hearly⟩⟩)⟩⟩

theorem resp2_ok : RuleInv Resp_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I pk(σ.ltkI)))) (by simp [Resp_2])
  simp only [Prem.fact, stateInv_user, ep] at h1
  obtain ⟨l, hpk, hii, hio⟩ := h1
  have hl : σ.ltkI = l := by have := (node_inj hpk).2; simpa using this
  subst hl
  have h2 := hprems (Prem.linear (LFact.user (Fact.Resp_1 σ.I σ.R σ.ltkR σ.ekR σ.X))) (by simp [Resp_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨-, hX, hyi, hy, hyf, hearly⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.I, σ.R,
    sign(⟪σ.X, pub "g" ^ₜ (σ.ekR)⟫, σ.ltkI),
    mac((σ.X) ^ₜ (σ.ekR), sign(⟪σ.X, pub "g" ^ₜ (σ.ekR)⟫, σ.ltkI))⟫))
    (by simp [Resp_2])
  simp only [Prem.fact, stateInv_In, es, em] at h3
  have hargs := tuple_args_publishable sig_known rfl h3 (by simp)
  have hsig := recv_sig (hargs (node "sign" [⟪σ.X, pub "g" ^ₜ (σ.ekR)⟫, σ.ltkI]) (by simp)) hio
  have hmac := mac_inv mac_role mac_nr (hargs (node "mac" [(σ.X) ^ₜ (σ.ekR),
    node "sign" [⟪σ.X, pub "g" ^ₜ (σ.ekR)⟫, σ.ltkI]]) (by simp))
  have hkm : ((σ.X) ^ₜ (σ.ekR)).Invariant tr := by rw [ex]; exact mkExp_Invariant hX.1 hyi
  have hk : KDF((σ.X) ^ₜ (σ.ekR)).Invariant tr := by
    rw [ek]; exact (node_Invariant_kdf kdf_role kdf_nr _ tr).2 (by simpa using hkm)
  have hacc : accR σ.ekR σ.I σ.R σ.X (pub "g" ^ₜ (σ.ekR))
      KDF((σ.X) ^ₜ (σ.ekR)) tr :=
    ⟨hk, rfl, rfl, hy, hyf, hearly, σ.ltkI, hio, hsig, hmac⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_2, List.mem_singleton] at ha
    subst ha
    exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.AcceptedR σ.ekR σ.I σ.R σ.X
    (pub "g" ^ₜ (σ.ekR)) KDF((σ.X) ^ₜ (σ.ekR))) (by simp [Resp_2])
  refine ⟨?_, by simp [Resp_2]⟩
  intro c hc
  simp only [Resp_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, ek _⟩, j, _, _, _, _, .inr hj⟩⟩

theorem reveal_ok : RuleInv Sessionkey_Reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SessionKey σ.tid σ.I σ.R σ.k))) (by simp [Sessionkey_Reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨km, hkm⟩, hd⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Sessionkey_Reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Sessionkey_Reveal], ?_⟩
  intro m hm
  simp only [Sessionkey_Reveal, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.SesskRev σ.tid) (by simp [Sessionkey_Reveal])
  have he := Trace.erase.mono tr tr' hle
  rw [hkm, node_label_kdf kdf_role kdf_nr]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  left
  show (revLabel (node "KDF" [km])).IsCorrupt trL
  rw [← hkm]
  exact ⟨σ.tid, i, actionAt_later hleL hi, derived_later hleL (derived_later he hd)⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, normal_ok.toF⟩
  · exact ⟨_, evil_ok.toF⟩
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, (init2_ok hbd).toF⟩
  · exact ⟨_, resp1_ok hbd⟩
  · exact ⟨_, resp2_ok.toF⟩
  · exact ⟨_, reveal_ok.toF⟩

/-! ## The lemmas -/

theorem usage_trP {trP : ProofTrace} {j : Nat} {u : Usage} {x : Bytes} (h : ephOk u x (trP.prefix j)) :
    x.usage trP = u := by
  rw [← Bytes.usage.mono _ _ _ (Trace.prefix_le trP j) h.1]; exact ephOk_usage h

theorem secret_trP {trP : ProofTrace} {j : Nat} {u : Usage} {x : Bytes} (h : ephOk u x (trP.prefix j)) :
    x.label trP = Label.secret := by
  rw [← label_trP h.1]; exact h.2.1

/-- Two usages of the same honest exponent. -/
theorem usage_eq {trP : ProofTrace} {j j' : Nat} {u v : Usage} {x : Bytes} (h : ephOk u x (trP.prefix j))
    (h' : ephOk v x (trP.prefix j')) : u = v := by
  rw [← usage_trP h, ← usage_trP h']

/-- A key of the uncorrupted `A` that is a key of `B` belongs to `A`. -/
theorem ltk_agent {trP : ProofTrace} {j j' : Nat} {l A B : Bytes} (hA : ltkOf l A (trP.prefix j))
    (hB : ltkOf l B (trP.prefix j')) (hnA : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.Corrupt A))) : A = B := by
  obtain ⟨hw, hA⟩ := hA
  obtain ⟨hw', hB⟩ := hB
  rcases hA with ⟨hls, hu⟩ | ⟨-, r, hr⟩
  · rcases hB with ⟨hls', hu'⟩ | ⟨hc, -⟩
    · have u1 : l.usage (trP.prefix j) = ltkUsage A := by
        rcases hu with hu | hu
        · exact hu
        · rw [hls] at hu; exact (secret_not_pub hu).elim
      have u2 : l.usage (trP.prefix j') = ltkUsage B := by
        rcases hu' with hu' | hu'
        · exact hu'
        · rw [hls'] at hu'; exact (secret_not_pub hu').elim
      rw [Bytes.usage.mono _ _ _ (Trace.prefix_le trP j) hw] at u1
      rw [Bytes.usage.mono _ _ _ (Trace.prefix_le trP j') hw'] at u2
      exact ltkUsage_inj (u1.symm.trans u2)
    · have hc' := Label.CanFlow.mono _ _ _ _ (prefix_erase_le trP j') hc
      rw [label_trP hw', ← label_trP hw, hls] at hc'
      exact (secret_not_pub hc').elim
  · exact (hnA ⟨r, actionAt_later (prefix_erase_le trP j) hr⟩).elim

/-- **What a MAC under a key material tells**: the signature it covers starts with the half-key
    `g^e` of the session that made it. -/
theorem mac_origin {k A' B sk : Bytes} {tr : ProofTrace}
    (h : macOk k (node "sign" [⟪A', B⟫, sk]) tr) :
    ∃ e, A' = pub "g" ^ₜ e ∧ k = B ^ₜ e ∧ macFrom e B sk tr := by
  obtain ⟨e, B', sk', hm, hk, hf⟩ := h
  have h1 := node_inj hm
  simp only [List.cons.injEq, and_true] at h1
  obtain ⟨-, ht, rfl⟩ := h1
  have := tuple_inj sig_known rfl (by simp) ht
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨e, rfl, hk, hf⟩

/-- A key material of two honest atoms is not corrupt, on the whole trace. -/
theorem km_nc (hbd : BytesDisjoint) {trP : ProofTrace} {e t : Bytes} (he : e.view? AppF = none)
    (ht : t.view? AppF = none) (hes : e.label trP = Label.secret) (hts : t.label trP = Label.secret) :
    ¬ (((pub "g" ^ₜ e) ^ₜ t).label trP).IsCorrupt trP.erase := fun h => by
  rcases dh_corrupt hbd ht he h with h' | h'
  · rw [hts] at h'; exact Label.not_isCorrupt_secret _ h'
  · rw [hes] at h'; exact Label.not_isCorrupt_secret _ h'

/-- A key material that is not corrupt on the whole trace was not publishable on a prefix. -/
theorem not_pub_prefix {trP : ProofTrace} {j : Nat} {km : Bytes} (hnc : ¬ (km.label trP).IsCorrupt trP.erase)
    (h : km.Publishable (trP.prefix j)) : False := by
  apply hnc
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.1)]
  exact corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (prefix_erase_le trP j) h.2)

/-- **A session with a key material that is not corrupt**: `km = (g^e)^tid` for the half-key `g^e`
    of the session that made the MAC it checked, of its peer's key. -/
theorem sess_view {trP : ProofTrace} (hinv : trP.Invariant) {j : Nat} {tid I R a b km : Bytes}
    (hnc : ¬ (km.label trP).IsCorrupt trP.erase) :
    (ActionAt trP.erase j (LAction.user (Action.AcceptedI tid I R a b (node "KDF" [km]))) →
      a = pub "g" ^ₜ tid ∧ ephOk (ekIUsage I R) tid (trP.prefix j) ∧ isFresh tid = true ∧
      ∃ e l, b = pub "g" ^ₜ e ∧ km = (pub "g" ^ₜ e) ^ₜ tid ∧
        ltkOf l R (trP.prefix j) ∧ macFrom e a l (trP.prefix j)) ∧
    (ActionAt trP.erase j (LAction.user (Action.AcceptedR tid I R a b (node "KDF" [km]))) →
      b = pub "g" ^ₜ tid ∧ ephOk (ekRUsage I R a) tid (trP.prefix j) ∧ isFresh tid = true ∧
      early a tid ∧ ∃ e l, a = pub "g" ^ₜ e ∧ km = (pub "g" ^ₜ e) ^ₜ tid ∧
        ltkOf l I (trP.prefix j) ∧ macFrom e b l (trP.prefix j)) := by
  refine ⟨fun ⟨rj, hrj, hmj⟩ => ?_, fun ⟨rj, hrj, hmj⟩ => ?_⟩
  · have hev : accI tid I R a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
    obtain ⟨-, rfl, hke, hx, hxf, l, hlo, -, hmac⟩ := hev
    rw [ek] at hke
    have := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at this
    subst this
    rcases hmac with hmac | hp
    · obtain ⟨e, rfl, hk, hf⟩ := mac_origin hmac
      exact ⟨rfl, hx, hxf, e, l, rfl, rfl, hlo, hf⟩
    · exact (not_pub_prefix hnc hp).elim
  · have hev : accR tid I R a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
    obtain ⟨-, rfl, hke, hy, hyf, hea, l, hlo, -, hmac⟩ := hev
    rw [ek] at hke
    have := (node_inj hke).2
    simp only [List.cons.injEq, and_true] at this
    subst this
    rcases hmac with hmac | hp
    · obtain ⟨e, rfl, hk, hf⟩ := mac_origin hmac
      exact ⟨rfl, hy, hyf, hea, e, l, rfl, rfl, hlo, hf⟩
    · exact (not_pub_prefix hnc hp).elim

theorem view_ephI {trP : ProofTrace} {j : Nat} {I R x : Bytes} (h : ephOk (ekIUsage I R) x (trP.prefix j)) :
    x.view? AppF = none := view_of_usage (ephOk_usage h) ekI_ne

theorem view_ephR {trP : ProofTrace} {j : Nat} {I R X x : Bytes} (h : ephOk (ekRUsage I R X) x (trP.prefix j)) :
    x.view? AppF = none := view_of_usage (ephOk_usage h) ekR_ne

theorem macFrom_view {trP : ProofTrace} {j : Nat} {e B sk : Bytes} (h : macFrom e B sk (trP.prefix j)) :
    e.view? AppF = none := by
  rcases h with ⟨_, _, h', -⟩ | ⟨_, _, _, h', -⟩
  · exact view_ephR h'
  · exact view_ephI h'

/-- **`KI_Perfect_Forward_Secrecy_I`**, proven with Bob DyLean's methodology. -/
theorem KI_Perfect_Forward_Secrecy_I_proof :
    KI_Perfect_Forward_Secrecy_I := by
  have hbd : BytesDisjoint := bytes_disjoint
  have hdj : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin _ ⟨ttest, I, R, sk, i1, k, hki, hkr, hi, hnI, hnR, hK, hns, hnp⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  have hi0 := hi
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI ttest I R hki hkr sk (trP.prefix i1) := Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, rfl, rfl, hx, hxf, l, hlR, hsig, hmac⟩ := hev
  have hxv := view_of_fresh hbd hxf
  -- the peer is honest: `Y = g^e` for a secret `e`
  obtain ⟨e, hYe, hew, hel, hef⟩ : ∃ e, hkr = pub "g" ^ₜ e ∧ e.WellFormed (trP.prefix i1) ∧
      e.label (trP.prefix i1) = Label.secret ∧ isFresh e = true := by
    rcases hsig with ⟨r, hr⟩ | ⟨e, B, hm, hew, hel, hef⟩
    · exact (hnR ⟨r, actionAt_later (prefix_erase_le trP i1) hr⟩).elim
    · have := tuple_inj sig_known rfl (by simp) hm
      simp only [List.cons.injEq, and_true] at this
      exact ⟨e, this.1, hew, hel, hef⟩
  subst hYe
  have hev := view_of_fresh hbd hef
  have hkmS := km_nc hbd hev hxv (by rw [← label_trP hew]; exact hel) (secret_trP hx)
  -- the test's MAC: made by the session of `e`
  have hmac' : macOk ((pub "g" ^ₜ e) ^ₜ ttest)
      (node "sign" [⟪pub "g" ^ₜ e, pub "g" ^ₜ ttest⟫, l]) (trP.prefix i1) :=
    hmac.resolve_right (not_pub_prefix hkmS)
  obtain ⟨e0, he0, -, hfrom⟩ := mac_origin hmac'
  obtain rfl := gx_inj hbd hev (macFrom_view hfrom) he0
  -- the attacker knows the key: a session that accepted it revealed it
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rw [ek] at hc hk2
  obtain ⟨tid, i, hi', j, I', R', a', b', hj⟩ := (kdf_corrupt kdf_role kdf_nr hc).resolve_right fun hargs => by
    have := hargs _ (List.mem_singleton.2 rfl)
    rw [label_trP (Bytes.wellFormed_of_invariant _ _
      (((node_Invariant_kdf kdf_role kdf_nr _ _).1 hk2) _ (List.mem_singleton.2 rfl)))] at this
    exact hkmS this
  have sv := sess_view hinv (j := j) (tid := tid) (I := I') (R := R') (a := a') (b := b') hkmS
  rcases hj with hj | hj
  · -- an initiator: `(g^e')^tid = (g^e)^ttest`
    obtain ⟨rfl, htx, htf, e', l', rfl, hkm', hlo', hfrom'⟩ := sv.1 hj
    have he'v := macFrom_view hfrom'
    rcases dh2 hbd hev hxv he'v (view_of_fresh hbd htf) hkm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hns ⟨i, hi'⟩
    · -- a reflection: `tid = e` and `e' = ttest`
      rcases hfrom with ⟨_, _, h', -⟩ | ⟨I0, R0, j0, h0, -, hj0⟩
      · exact ekIR_ne (usage_eq htx h')
      rcases hfrom' with ⟨_, _, h', -⟩ | ⟨I1, R1, j1, h1, -, hj1⟩
      · exact ekIR_ne (usage_eq hx h')
      -- `e` accepted before the test, `ttest` before `e`: one acceptance each
      rw [Trace.erase_prefix] at hj0 hj1
      obtain ⟨hlt0, hj0'⟩ := actionAt_prefix hj0
      obtain ⟨hlt1, hj1'⟩ := actionAt_prefix hj1
      have e1 := acceptedI_same_event hdj h hlin hj0' hj
      have e2 := acceptedI_same_event hdj h hlin hj1' hi0
      omega
  · -- a responder: `(g^e')^tid = (g^e)^ttest`
    obtain ⟨rfl, hty, htf, hea, e', l', rfl, hkm', hlo', hfrom'⟩ := sv.2 hj
    have he'v := macFrom_view hfrom'
    rcases dh2 hbd hev hxv he'v (view_of_fresh hbd htf) hkm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ekIR_ne (usage_eq hx hty)
    · -- `tid = e`, a responder: the test's partner
      obtain ⟨I0, R0, h0, hl0, -⟩ := hfrom.resolve_right fun ⟨_, _, _, h0, _⟩ => ekIR_ne (usage_eq h0 hty)
      obtain ⟨rfl, rfl, -⟩ := ekRUsage_inj (usage_eq h0 hty)
      obtain rfl := ltk_agent hlR hl0 hnR
      -- its peer `I'`: the MAC it checked was made by the test session
      rcases hfrom' with ⟨_, _, h', -⟩ | ⟨I1, R1, j1, h1, hl1, -⟩
      · exact ekIR_ne (usage_eq hx h')
      obtain ⟨rfl, rfl⟩ := ekIUsage_inj (usage_eq hx h1)
      obtain rfl := ltk_agent hl1 hlo' hnI
      exact hnp ⟨i, j, e, _, hi', hj⟩

/-- **`KI_Perfect_Forward_Secrecy_R`**, proven with Bob DyLean's methodology. -/
theorem KI_Perfect_Forward_Secrecy_R_proof : KI_Perfect_Forward_Secrecy_R := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ ⟨ttest, I, R, sk, i1, k, hki, hkr, hi, hnI, hnR, hK, hns, hnp⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accR ttest I R hki hkr sk (trP.prefix i1) := Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, rfl, rfl, hy, hyf, ⟨tT, htT, hearly⟩, l, hlI, hsig, hmac⟩ := hev
  have hyv := view_of_fresh hbd hyf
  obtain ⟨e, hXe, hew, hel, hef⟩ : ∃ e, hki = pub "g" ^ₜ e ∧ e.WellFormed (trP.prefix i1) ∧
      e.label (trP.prefix i1) = Label.secret ∧ isFresh e = true := by
    rcases hsig with ⟨r, hr⟩ | ⟨e, B, hm, hew, hel, hef⟩
    · exact (hnI ⟨r, actionAt_later (prefix_erase_le trP i1) hr⟩).elim
    · have := tuple_inj sig_known rfl (by simp) hm
      simp only [List.cons.injEq, and_true] at this
      exact ⟨e, this.1, hew, hel, hef⟩
  subst hXe
  have hev := view_of_fresh hbd hef
  have hkmS := km_nc hbd hev hyv (by rw [← label_trP hew]; exact hel) (secret_trP hy)
  have hmac' : macOk ((pub "g" ^ₜ e) ^ₜ ttest)
      (node "sign" [⟪pub "g" ^ₜ e, pub "g" ^ₜ ttest⟫, l]) (trP.prefix i1) :=
    hmac.resolve_right (not_pub_prefix hkmS)
  obtain ⟨e0, he0, -, hfrom⟩ := mac_origin hmac'
  obtain rfl := gx_inj hbd hev (macFrom_view hfrom) he0
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rw [ek] at hc hk2
  obtain ⟨tid, i, hi', j, I', R', a', b', hj⟩ := (kdf_corrupt kdf_role kdf_nr hc).resolve_right fun hargs => by
    have := hargs _ (List.mem_singleton.2 rfl)
    rw [label_trP (Bytes.wellFormed_of_invariant _ _
      (((node_Invariant_kdf kdf_role kdf_nr _ _).1 hk2) _ (List.mem_singleton.2 rfl)))] at this
    exact hkmS this
  have sv := sess_view hinv (j := j) (tid := tid) (I := I') (R := R') (a := a') (b := b') hkmS
  rcases hfrom with ⟨I0, R0, h0, hl0, ⟨te, hte, hearly0⟩⟩ | ⟨I0, R0, j0, h0, hl0, -⟩
  · -- the MAC was made by a responder `e` that received `g^ttest`: `e = ttest`, by their ages
    have h1 : tT ≤ te := hearly0 tT (by rw [gx_eq hbd hyv, htT])
    have h2 : te ≤ tT := hearly te (by rw [gx_eq hbd hev, hte])
    obtain rfl : e = ttest := by rw [hte, htT, show te = tT by omega]
    rcases hj with hj | hj
    · obtain ⟨rfl, htx, htf, e', l', rfl, hkm', -, hf'⟩ := sv.1 hj
      rcases dh2 hbd hev hyv (macFrom_view hf') (view_of_fresh hbd htf) hkm' with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact ekIR_ne (usage_eq htx hy)
      · exact ekIR_ne (usage_eq htx hy)
    · obtain ⟨rfl, -, htf, -, e', l', rfl, hkm', -, hf'⟩ := sv.2 hj
      rcases dh2 hbd hev hyv (macFrom_view hf') (view_of_fresh hbd htf) hkm' with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact hns ⟨i, hi'⟩
      · exact hns ⟨i, hi'⟩
  · -- the MAC was made by an initiator `e` of `I` that accepted `g^ttest`
    obtain rfl := ltk_agent hlI hl0 hnI
    rcases hj with hj | hj
    · obtain ⟨rfl, htx, htf, e', l', rfl, hkm', hlo', hf'⟩ := sv.1 hj
      rcases dh2 hbd hev hyv (macFrom_view hf') (view_of_fresh hbd htf) hkm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ekIR_ne (usage_eq htx hy)
      · -- `tid = e`, an initiator: the test's partner
        obtain ⟨rfl, rfl⟩ := ekIUsage_inj (usage_eq h0 htx)
        obtain ⟨I1, R1, h1, hl1, -⟩ := hf'.resolve_right fun ⟨_, _, _, h1, _⟩ => ekIR_ne (usage_eq h1 hy)
        obtain ⟨rfl, rfl, -⟩ := ekRUsage_inj (usage_eq h1 hy)
        obtain rfl := ltk_agent hl1 hlo' hnR
        exact hnp ⟨i, j, e, _, hi', hj⟩
    · obtain ⟨rfl, hty, htf, -, e', l', rfl, hkm', -, hf'⟩ := sv.2 hj
      rcases dh2 hbd hev hyv (macFrom_view hf') (view_of_fresh hbd htf) hkm' with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact hns ⟨i, hi'⟩
      · exact ekIR_ne (usage_eq h0 hty)

end STS_MAC_fix1

/-
  Design document §14 item 38 (D204, D205) and item 33 (D153, D210): `Session_Key_Secrecy` of
  `examples/csf26-ac/fast/TAK1.spthy` (and its identical copy in `multiset-UD/bilinear/`), the copy of
  TAK-1 whose multiset union is the user-defined AC symbol `add`, printed by Tamarin. Like the `sp14`
  copy (`Distribution/examples/sp14/TAK1/Proofs.lean`) and unlike the builtin original `ake/bilinear/TAK1`
  (whose lemma Tamarin does not decide in time), it reveals `kdf(sessKey)`. The proof of the `sp14`
  copy, ported (`scripts/port_ac_multiset.py`; `KnownEqsAC` and the `_ac` proof setup): the printed rules
  write out the `let`s, the unions are `add(add(A, B), C)` and `add(add(tag(XB), tag(XC)), tag(XA))`,
  and the conclusion's disjunctions nest to the left. The original's description follows.
-/
/-
  Design document §14 item 33 (step 4, D153) and §16: `Session_Key_Secrecy` of
  `examples/sp14/TAK1.spthy` (the tripartite authenticated key agreement TAK-1 with bilinear
  pairing), proven with Bob DyLean's methodology and the label rule of points.

  The protocol: `A` sends `XA = pmult(~ex, 'P')` (logging `Origin(~ex, XA)`), receives `XB` and `XC`,
  and accepts `kdf(<em(XB, XC)^~ex, em(pkB, pkC)^~ea, A + B + C, tag(XA) + tag(XB) + tag(XC)>)`,
  with its long-term key `~ea` and the public keys `pkB = pmult(~eb, 'P')`, `pkC = pmult(~ec, 'P')`.

  The labels, usages and predicates:
  * a long-term key of `A` is corrupt once `LtkRev(A)` is logged (usage `ltkUsage A`), an ephemeral
    scalar `x` once `EphkRev(x)` is (usage `ephUsage`);
  * points (`AppPreds.ptPub`, D153): `pmult(x, 'P')` of one atom is public, as every party sends
    its point and its public key; a pairing power `em(P, Q)^f` is public for a product `f` of two
    such scalars (`dhPub := DefaultPub2`);
  * `kdf` is a key derivation (role `kdf`): its label is corrupt once a session that accepted the
    key revealed it (`revLabel`), or when its argument is, i.e. all four components.
  The component `em(pkB, pkC)^~ea = em('P', 'P')^(~eb*~ec*~ea)` is a pairing power of three
  long-term keys, corrupt only if one of them is (`dhPart_corrupt_three`); with origins for `XB`
  and `XC` (`pmult(s1, 'P')`, `pmult(s2, 'P')`), `em(XB, XC)^~ex = em('P', 'P')^(s1*s2*~ex)` is
  corrupt only if an ephemeral scalar is. A revealed key gives a session with the same `kdf`
  argument, hence the same session string (`Sid`).

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` and
  `TraceDisjoint` (design document §17).
-/
import Distribution.examples.csf26_ac.Shared.BpBaseACTAK1
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.ProtocolProofs.BPLabels

open DY Tamarin
open Tamarin.Notation

namespace TAK1

#tamarin_proof_traces roles [("kdf", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the messages -/

/-- The label of `A`'s long-term keys: corrupt once `LtkRev(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkRev A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "TAK1Ltk", tag := "", data := some A }

/-- The label of an ephemeral scalar: corrupt once `EphkRev` of it is logged. -/
def ephLabel (x : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.EphkRev x))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ephUsage : Usage := { type := "TAK1Eph", tag := "", data := none }

/-- The session `tid` accepted the key `k`. -/
def derived (tr : ExecTrace) (tid k : Bytes) : Prop :=
  ∃ j A B C XA tB tC, ActionAt tr j (LAction.user (Action.Accept tid A B C XA tB tC k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {tid k : Bytes} (h : derived tr1 tid k) :
    derived tr2 tid k :=
  let ⟨j, A, B, C, XA, tB, tC, h⟩ := h; ⟨j, A, B, C, XA, tB, tC, actionAt_later hle h⟩

/-- Corrupt once a session that accepted the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧ derived tr tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, hi, hd⟩ => ⟨tid, i, actionAt_later hle hi, derived_later hle hd⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ args := revLabel (node "kdf" args)
  dhPub f := Label.ofProp (DefaultPub2 f)
  ptPub := some (fun _ f => Label.ofProp (DefaultPub f))

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

section Forms

variable [Bytes.Invariants.Def]

/-- A long-term key of `A`: its label and usage; a fresh value. -/
def ltkOk (e A : Bytes) (tr : ProofTrace) : Prop :=
  (e.Invariant tr ∧ e.label tr = ltkLabel A ∧ e.HasUsage (ltkUsage A) tr) ∧ isFresh e = true

/-- An ephemeral scalar: its label and usage; a fresh value. -/
def ephOk (x : Bytes) (tr : ProofTrace) : Prop :=
  (x.Invariant tr ∧ x.label tr = ephLabel x ∧ x.HasUsage ephUsage tr) ∧ isFresh x = true

/-- The point `pmult(x, 'P')`. -/
def pt (x : Bytes) : Bytes := node "pmult" [x, pub "P"]

/-- The session string of a session: the tags of its three points and its three parties. -/
def sidOf (A B C XA tB tC : Bytes) : Bytes := ⟪add(add(tB, tC), tag(XA)), add(add(A, B), C)⟫

/-- The session `tid` of `A` with `B` and `C` accepted `k`: with points `XB`, `XC` (`tB = tag(XB)`,
    `tC = tag(XC)`) and long-term keys `ea`, `eb`, `ec`,
    `k = kdf(<em(XB, XC)^tid, em(pkB, pkC)^ea, A + B + C, tag(XA) + tB + tC>)`; its instance logs
    `Sid` with the session string, and `Match` only with it. -/
def accOk (tid A B C XA tB tC k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ephOk tid tr ∧ XA = pt tid ∧ ∃ XB XC ea eb ec, tB = tag(XB) ∧ tC = tag(XC) ∧
    ltkOk ea A tr ∧ ltkOk eb B tr ∧ ltkOk ec C tr ∧
    k = node "kdf" [⟪mkExp (mkEm XB XC) tid, mkExp (mkEm (pt eb) (pt ec)) ea, add(add(A, B), C),
      add(add(tB, tC), tag(XA))⟫] ∧
    LAction.user (Action.Sid tid (sidOf A B C XA tB tC)) ∈ acts ∧
    ∀ s, LAction.user (Action.Match tid s) ∈ acts → s = sidOf A B C XA tB tC

end Forms

theorem ltkOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {e A : Bytes} (h : ltkOk e A tr1) : ltkOk e A tr2 :=
  ⟨lift3 hle h.1, h.2⟩

theorem ephOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {x : Bytes} (h : ephOk x tr1) : ephOk x tr2 :=
  ⟨lift3 hle h.1, h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A e => ltkOk e A tr
    | .Pk A p => ∃ e, p = pt e ∧ ltkOk e A tr
    | .EphKey x => ephOk x tr
    | .SessKey tid k => k.Invariant tr ∧ (∃ x, k = node "kdf" [x]) ∧ derived tr.erase tid k
    | .PState1 x _ _ _ => ephOk x tr
    | .PState2 x _ _ _ tB tC e => ephOk x tr ∧ ∃ XB XC, tB = tag(XB) ∧ tC = tag(XC) ∧
        e = mkEm XB XC ∧ XB.Publishable tr ∧ XC.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A e => exact ltkOk_later hle h
    | Pk A p => obtain ⟨e, rfl, h⟩ := h; exact ⟨e, rfl, ltkOk_later hle h⟩
    | EphKey x => exact ephOk_later hle h
    | SessKey tid k =>
      obtain ⟨hk, hx, hd⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, derived_later he hd⟩
    | PState1 x A B C => exact ephOk_later hle h
    | PState2 x A B C tB tC e =>
      obtain ⟨hx, XB, XC, h1, h2, h3, hB, hC⟩ := h
      exact ⟨ephOk_later hle hx, XB, XC, h1, h2, h3,
        Bytes.Publishable.mono_fast _ _ _ hle hB, Bytes.Publishable.mono_fast _ _ _ hle hC⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Origin x X => X = pt x ∧ ephOk x tr
    | .Accept tid A B C XA tB tC k => accOk tid A B C XA tB tC k acts tr
    | _ => True

#tamarin_proof_trace_invariant_ac

/-- The products of two default public scalars are closed under dropping known atoms. -/
instance : Tamarin.DHDrop := ⟨fun tr _ => Tamarin.dhDropAt_default2 (fun _ => rfl) tr⟩

/-- The default public scalars and their products are closed (D153). -/
instance : Tamarin.BPDrop := ⟨fun tr _ => .inr (Tamarin.bpDropAt_default rfl (fun _ => rfl) tr)⟩

#tamarin_proof_attacker_bp_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

/-! ## Messages -/

theorem ek (xs : List Bytes) : app sig "kdf" xs = node "kdf" xs := TamarinDyLean.app_of_freeSym sig (by decide) xs
theorem et (xs : List Bytes) : app sig "tag" xs = node "tag" xs := TamarinDyLean.app_of_freeSym sig (by decide) xs

theorem app_union (args : List Bytes) : app sig "add" args = mkUnionN "add" args :=
  app_acN' sig_multiset (by decide) (by decide) (by decide) sig_ac rfl (by decide) args

/-- A union of publishable values is publishable. -/
theorem add_publishable {x y : Bytes} {tr : ProofTrace} (hx : x.Publishable tr) (hy : y.Publishable tr) :
    (add(x, y)).Publishable tr := by
  show (app sig "add" [x, y]).Publishable tr
  rw [app_union]
  exact mkUnionN_publishable (by decide) (by decide) (by decide) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hx, hy⟩)
theorem kdf_role : AppRoles.role "kdf" = some .kdf := rfl

theorem tag_inj {x y : Bytes} (h : tag(x) = tag(y)) : x = y := by
  rw [et, et] at h
  have := (node_inj h).2
  simpa using this

theorem pub_view (hbd : BytesDisjoint) (s : String) : (pub s).view? AppF = none := hbd.app_lit _

theorem atom_of_fresh (hbd : BytesDisjoint) {x : Bytes} (h : isFresh x = true) : dhFactors x = [(x, 1)] :=
  dhFactors_of_none (view_of_fresh hbd h)

/-- `pmult(x, 'P')` of a fresh value is the point `pt x`. -/
theorem pmult_eq (hbd : BytesDisjoint) {x : Bytes} (hx : isFresh x = true) : pmult(x, pub "P") = pt x := by
  show app sig "pmult" [x, pub "P"] = _
  rw [app_pmult sig_dh sig_bp]
  exact mkPMult_atom (atom_of_fresh hbd hx) (ne_one_of_view (view_of_fresh hbd hx)) (pub_view hbd "P")

theorem pt_inj {x y : Bytes} (h : pt x = pt y) : x = y := by
  have := (node_inj h).2; simp only [List.cons.injEq, and_true] at this; exact this

/-- A point of a fresh value is publishable (D153). -/
theorem pt_publishable (hbd : BytesDisjoint) {x : Bytes} {tr : ProofTrace} (hxi : x.Invariant tr)
    (hx : isFresh x = true) : (pt x).Publishable tr :=
  pmult_atom_publishable rfl (pub_publishable "P" tr) hxi (atom_of_fresh hbd hx)

theorem em_eq (p q : Bytes) : em(p, q) = mkEm p q := app_em sig_dh sig_bp p q
theorem exp_eq (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp sig_dh x e

/-- **A pairing power of three atoms is corrupt only if one of them is**:
    `em(pt b, pt c)^a = em('P', 'P')^(b*c*a)`. -/
theorem three_corrupt (hbd : BytesDisjoint) {a b c : Bytes} {T : ProofTrace} {E : ExecTrace}
    (ha : isFresh a = true) (hb : isFresh b = true) (hc : isFresh c = true)
    (h : ((mkExp (mkEm (pt b) (pt c)) a).label T).IsCorrupt E) :
    (a.label T).IsCorrupt E ∨ (b.label T).IsCorrupt E ∨ (c.label T).IsCorrupt E := by
  have hav := atom_of_fresh hbd ha
  have hbv := atom_of_fresh hbd hb
  have hcv := atom_of_fresh hbd hc
  have hbc : mkMult [b, c] ≠ node "one" [] := mkMult_atoms_ne_one hcv hbv
  have hbca : mkMult [mkMult [b, c], a] ≠ node "one" [] := by
    apply ne_one_of_fw (a := a)
    rw [fw_mkMult2, fw_mkMult2, fw_atomic hav, fw_atomic hbv, fw_atomic hcv]
    split <;> split <;> simp
  unfold pt at h
  rw [mkEm_same hbc, mkExp_exp (ne_one_of_view (view_of_fresh hbd ha)) hbca] at h
  rcases dhPart_corrupt_three (fun _ => rfl) (fun e => by rw [fw_mkMult2, fw_mkMult2]) hbv hcv hav
    (exp_corrupt_iff.1 h).2 with h' | h' | h'
  · exact .inr (.inl h')
  · exact .inr (.inr h')
  · exact .inl h'

/-- A pairing of points with the invariant has it. -/
theorem key_Invariant {XB XC x : Bytes} {tr : ProofTrace} (hB : XB.Invariant tr) (hC : XC.Invariant tr)
    (hx : x.Invariant tr) : (mkExp (mkEm XB XC) x).Invariant tr :=
  mkExp_Invariant (mkEm_Invariant hB hC) hx

/-! ## The rules keep the invariant -/

theorem register_ok (hbd : BytesDisjoint) :
    RuleInvF Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  have hf0 := (hfresh 0 (by decide)).1
  have hok : ltkOk fr[0] σ.A tr' := ⟨h0, hf0⟩
  have hpt : pmult(Register_pk.ea fr, pub "P") = pt fr[0] := pmult_eq hbd hf0
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hok
    · exact ⟨fr[0], hpt, hok⟩
  · intro m hm
    simp only [Register_pk, List.mem_singleton] at hm
    subst hm
    rw [hpt]
    exact pt_publishable hbd h0.1 hf0⟩

theorem reveal_ltk_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ea))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨⟨hl, hlab, -⟩, -⟩ := hp
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkRev σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem reveal_ephk_ok : RuleInv Reveal_ephk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ephk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.EphKey σ.ek))) (by simp [Reveal_ephk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨⟨hl, hlab, -⟩, -⟩ := hp
  refine ⟨by simp [Reveal_ephk], ?_⟩
  intro m hm
  simp only [Reveal_ephk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.EphkRev σ.ek) (by simp [Reveal_ephk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem reveal_sessk_ok : RuleInv Reveal_sessk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SessKey σ.sid kdf(σ.sessKey)))) (by simp [Reveal_sessk])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, -, hd⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Reveal_sessk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_sessk], ?_⟩
  intro m hm
  simp only [Reveal_sessk, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.SesskRev σ.sid) (by simp [Reveal_sessk])
  have he := Trace.erase.mono tr tr' hle
  rw [ek] at hd ⊢
  rw [node_label_kdf kdf_role (by decide)]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  left
  show (revLabel (node "kdf" [σ.sessKey])).IsCorrupt trL
  exact ⟨σ.sid, i, actionAt_later hleL hi, derived_later hleL (derived_later he hd)⟩⟩

theorem proto1_ok (hbd : BytesDisjoint) :
    RuleInvF Proto1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ _
  obtain ⟨hA, hB, hC⟩ := hwf
  have h0 := hfr 0 (by decide)
  have hf0 := (hfresh 0 (by decide)).1
  have hok : ephOk fr[0] tr := ⟨h0, hf0⟩
  have hXA : pmult(Proto1.ex fr, pub "P") = pt fr[0] := pmult_eq hbd hf0
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Proto1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨hXA, hok⟩
    · trivial
  intro tr' hle _ _
  have hok' := ephOk_later hle hok
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Proto1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hok'
    · exact hok'
  · intro m hm
    simp only [Proto1, List.mem_singleton] at hm
    subst hm
    rw [hXA]
    exact pt_publishable hbd hok'.1.1 hf0⟩

theorem proto2_ok : RuleInv Proto2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.PState1 σ.ex σ.A σ.B σ.C))) (by simp [Proto2])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.linear (LFact.In σ.XB)) (by simp [Proto2])
  simp only [Prem.fact, stateInv_In] at h2
  have h3 := hprems (Prem.linear (LFact.In σ.XC)) (by simp [Proto2])
  simp only [Prem.fact, stateInv_In] at h3
  refine ⟨by simp [eventInv_mkInstance, Proto2], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [Proto2]⟩
  intro c hc
  simp only [Proto2, List.mem_singleton] at hc
  subst hc
  exact ⟨ephOk_later hle h1, σ.XB, σ.XC, rfl, rfl, em_eq _ _,
    Bytes.Publishable.mono_fast _ _ _ hle h2, Bytes.Publishable.mono_fast _ _ _ hle h3⟩⟩

theorem proto3_ok (hbd : BytesDisjoint) : RuleInv Proto3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨hfx, hA, hB, hC, -, -, -, hfa, hfb, hfc⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.PState2 σ.ex σ.A σ.B σ.C tag(σ.XB) tag(σ.XC) σ.emXBXC)))
    (by simp [Proto3])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hx, XB', XC', hB', hC', hem, hXB, hXC⟩ := h1
  obtain rfl := tag_inj hB'
  obtain rfl := tag_inj hC'
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ea))) (by simp [Proto3])
  simp only [Prem.fact, stateInv_user] at h2
  have hpb : pmult(σ.eb, pub "P") = pt σ.eb := pmult_eq hbd hfb
  have hpc : pmult(σ.ec, pub "P") = pt σ.ec := pmult_eq hbd hfc
  have hXA : pmult(σ.ex, pub "P") = pt σ.ex := pmult_eq hbd hfx
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.B pmult(σ.eb, pub "P")))) (by simp [Proto3])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨eb, hpkb, hebk⟩ := h3
  obtain rfl := pt_inj (hpb.symm.trans hpkb)
  have h4 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.C pmult(σ.ec, pub "P")))) (by simp [Proto3])
  simp only [Prem.fact, stateInv_user] at h4
  obtain ⟨ec, hpkc, heck⟩ := h4
  obtain rfl := pt_inj (hpc.symm.trans hpkc)
  have hkey : kdf(⟪σ.emXBXC ^ₜ σ.ex, em(pmult(σ.eb, pub "P"), pmult(σ.ec, pub "P")) ^ₜ σ.ea,
      add(add(σ.A, σ.B), σ.C), add(add(tag(σ.XB), tag(σ.XC)), tag(pmult(σ.ex, pub "P")))⟫) =
      node "kdf" [⟪mkExp (mkEm σ.XB σ.XC) σ.ex, mkExp (mkEm (pt σ.eb) (pt σ.ec)) σ.ea,
        add(add(σ.A, σ.B), σ.C), add(add(tag(σ.XB), tag(σ.XC)), tag(pt σ.ex))⟫] := by
    rw [ek, hpb, hpc, hXA, em_eq, exp_eq, exp_eq, hem]
  -- the invariant of the key
  have hUp : (add(add(σ.A, σ.B), σ.C)).Publishable tr :=
    add_publishable (add_publishable (isPub_publishable hA tr) (isPub_publishable hB tr)) (isPub_publishable hC tr)
  have htag : ∀ x : Bytes, x.Publishable tr → (tag(x)).Publishable tr := fun x hx => by
    rw [et]
    exact node_publishable (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hx)
  have hXAp : (pt σ.ex).Publishable tr := pt_publishable hbd hx.1.1 hfx
  have hTp : (add(add(tag(σ.XB), tag(σ.XC)), tag(pt σ.ex))).Publishable tr :=
    add_publishable (add_publishable (htag _ hXB) (htag _ hXC)) (htag _ hXAp)
  have hki : (node "kdf" [⟪mkExp (mkEm σ.XB σ.XC) σ.ex, mkExp (mkEm (pt σ.eb) (pt σ.ec)) σ.ea,
      add(add(σ.A, σ.B), σ.C), add(add(tag(σ.XB), tag(σ.XC)), tag(pt σ.ex))⟫]).Invariant tr := by
    rw [node_Invariant_kdf kdf_role (by decide)]
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    refine tuple_InvariantAC sig_knownAC rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨key_Invariant hXB.1 hXC.1 hx.1.1,
      key_Invariant (pt_publishable hbd hebk.1.1 hfb).1 (pt_publishable hbd heck.1.1 hfc).1 h2.1.1,
      hUp.1, hTp.1⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Proto3, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rw [hkey, hXA]
      refine ⟨hki, hx, rfl, σ.XB, σ.XC, σ.ea, σ.eb, σ.ec, rfl, rfl, h2, hebk, heck, rfl, ?_, ?_⟩
      · simp [Proto3, sidOf, hXA]
      · intro s hs
        simp [Proto3, sidOf] at hs
        rw [hs, hXA]; rfl
    · trivial
    · trivial
  · intro tr' hle _ hlog
    refine ⟨?_, by simp [Proto3]⟩
    intro c hc
    simp only [Proto3, List.mem_singleton] at hc
    subst hc
    obtain ⟨i, hi⟩ := actionAt_of_logged hlog
      (a := Action.Accept σ.ex σ.A σ.B σ.C pmult(σ.ex, pub "P") tag(σ.XB) tag(σ.XC)
        kdf(⟪σ.emXBXC ^ₜ σ.ex, em(pmult(σ.eb, pub "P"), pmult(σ.ec, pub "P")) ^ₜ σ.ea,
          add(add(σ.A, σ.B), σ.C), add(add(tag(σ.XB), tag(σ.XC)), tag(pmult(σ.ex, pub "P")))⟫))
      (by simp [Proto3])
    rw [hkey] at hi ⊢
    exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hki, ⟨_, rfl⟩, i, _, _, _, _, _, _, hi⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok hbd⟩
  · exact ⟨_, reveal_ltk_ok.toF⟩
  · exact ⟨_, reveal_ephk_ok.toF⟩
  · exact ⟨_, reveal_sessk_ok.toF⟩
  · exact ⟨_, proto1_ok hbd⟩
  · exact ⟨_, proto2_ok.toF⟩
  · exact ⟨_, (proto3_ok hbd).toF⟩

/-! ## The lemma -/

theorem ltk_rev {T : ProofTrace} {j : Nat} {e A : Bytes} {E : ExecTrace} (h1 : ltkOk e A (T.prefix j))
    (h : (e.label T).IsCorrupt E) : ∃ i, ActionAt E i (LAction.user (Action.LtkRev A)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h1.1.1), h1.1.2.1] at h; exact h

theorem eph_rev {T : ProofTrace} {j : Nat} {x : Bytes} {E : ExecTrace} (h1 : ephOk x (T.prefix j))
    (h : (x.label T).IsCorrupt E) : ∃ i, ActionAt E i (LAction.user (Action.EphkRev x)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h1.1.1), h1.1.2.1] at h; exact h

/-- **`Session_Key_Secrecy`**, proven with Bob DyLean's methodology: a known session key
    `kdf(<em(XB, XC)^ex, em(pkB, pkC)^ea, …>)` was revealed by a session with the same `kdf` argument,
    hence the same session string, or both pairing powers are corrupt: the second gives a revealed
    long-term key of `A`, `B` or `C`; with origins for `XB` and `XC`, the first a revealed ephemeral
    scalar of the test session or of the two origins. -/
theorem Session_Key_Secrecy_proof : Session_Key_Secrecy := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ stest A B C XA XB XC k sS i j ⟨⟨hi, hK⟩, hM⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hacc : accOk stest A B C XA tag(XB) tag(XC) k ri.actions (trP.prefix i) :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨-, hex, -, XB', XC', ea, eb, ec, hB', hC', hea, heb, hec, hk, -, hmatch⟩ := hacc
  obtain rfl := tag_inj hB'
  obtain rfl := tag_inj hC'
  -- the session string of `Match`
  obtain ⟨riM, hriM, hmM⟩ := hM
  obtain rfl := eventLoggedAt_unique hriM hri
  have hsS := hmatch sS hmM
  -- the key is known, so its label is corrupt
  obtain ⟨hki, hkc⟩ := known_corrupt hinv hK
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), hk] at hkc
  rcases kdf_corrupt kdf_role (by decide) hkc with ⟨tid, n, hn, j', A', B', C', XA', tB', tC', hj'⟩ | hargs
  · -- a session `tid` that accepted the key revealed it: its session string is the test's
    left; left
    obtain ⟨ri', hri', hm'⟩ := hj'
    have hacc' := (Trace.eventInv_of_eventLoggedAt ri' j' trP hinv hri' _ hm' :
      accOk tid A' B' C' XA' tB' tC' _ ri'.actions (trP.prefix j'))
    obtain ⟨-, -, -, XB'', XC'', ea', eb', ec', -, -, -, -, -, hk', hsid', -⟩ := hacc'
    have ha := (node_inj hk').2
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨-, -, hU, hT⟩ := tuple4_inj ha
    refine ⟨j', n, tid, ⟨ri', hri', ?_⟩, hn⟩
    rw [hsS]
    unfold sidOf at hsid' ⊢
    rw [hU, hT]
    exact hsid'
  · have hm := hargs _ (List.mem_singleton.2 rfl)
    have hK1 := tuple_corruptAC sig_knownAC rfl hm (mkExp (mkEm XB XC) stest) (by simp)
    have hK2 := tuple_corruptAC sig_knownAC rfl hm (mkExp (mkEm (pt eb) (pt ec)) ea) (by simp)
    have hltk : ((∃ m, ActionAt trP.erase m (LAction.user (Action.LtkRev A))) ∨
        (∃ m, ActionAt trP.erase m (LAction.user (Action.LtkRev B)))) ∨
        ∃ m, ActionAt trP.erase m (LAction.user (Action.LtkRev C)) := by
      rcases three_corrupt hbd hea.2 heb.2 hec.2 hK2 with h' | h' | h'
      · exact .inl (.inl (ltk_rev hea h'))
      · exact .inl (.inr (ltk_rev heb h'))
      · exact .inr (ltk_rev hec h')
    by_cases hO : (∃ k s, ActionAt trP.erase k (LAction.user (Action.Origin s XB))) ∧
        (∃ k s, ActionAt trP.erase k (LAction.user (Action.Origin s XC)))
    · -- origins for both points: an ephemeral scalar is revealed
      obtain ⟨⟨k1, s1, r1, hr1, hm1⟩, ⟨k2, s2, r2, hr2, hm2⟩⟩ := hO
      have ho1 : XB = pt s1 ∧ ephOk s1 (trP.prefix k1) :=
        Trace.eventInv_of_eventLoggedAt r1 k1 trP hinv hr1 _ hm1
      have ho2 : XC = pt s2 ∧ ephOk s2 (trP.prefix k2) :=
        Trace.eventInv_of_eventLoggedAt r2 k2 trP hinv hr2 _ hm2
      right
      refine ⟨k1, k2, s1, s2, ⟨⟨r1, hr1, hm1⟩, ⟨r2, hr2, hm2⟩⟩, hltk, ?_⟩
      rw [ho1.1, ho2.1] at hK1
      rcases three_corrupt hbd hex.2 ho1.2.2 ho2.2.2 hK1 with h' | h' | h'
      · exact .inl (.inl (eph_rev hex h'))
      · exact .inl (.inr (eph_rev ho1.2 h'))
      · exact .inr (eph_rev ho2.2 h')
    · -- a point without origin: a revealed long-term key suffices
      left; right
      refine ⟨?_, hltk⟩
      by_cases hc : ∃ k s, ActionAt trP.erase k (LAction.user (Action.Origin s XC))
      · exact .inr fun hb => hO ⟨hb, hc⟩
      · exact .inl hc

end TAK1

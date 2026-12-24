/-
  Design document §14 item 33 (bilinear pairing, D153, D210) and §16:
  `key_secrecy_ephemeral_no_WPFS` of `examples/ake/bilinear/Chen_Kudla.spthy` (the identity-based key
  exchange of Chen and Kudla, with the two pairings concatenated), proven with Bob DyLean's methodology
  and the base-aware label rule of pairing powers.

  The protocol: the key generation center creates the master key `~msk`, publishes
  `mpk = pmult(~msk, 'P')` and gives each agent `ID` the key `pmult(~msk, hp(ID))`. The initiator `A`
  sends `X = pmult(~ex, 'P')`, receives `Y` and accepts
  `kdf(<em(hp(B), mpk)^~ex, em(skA, Y), pmult(~ex, Y), A, B, X, Y>)`; the responder `B` receives `X`,
  sends `Y = pmult(~ey, 'P')` and accepts `kdf(<em(skB, X), em(hp(A), mpk)^~ey, pmult(~ey, X), A, B, X, Y>)`.

  The labels, usages and predicates:
  * a master key is corrupt once `MskRev()` is logged, an ephemeral scalar `x` once `EphkRev(x)` is;
  * points (`AppPreds.ptPub`, D153): the public scalars of `'P'` are the single atoms (every party sends
    `pmult(~x, 'P')`), those of `hp(X)` the single atoms once `LtkRev(X)` is logged (`condPub`);
  * powers by their base (`AppPreds.dhPubB`, D210, `bpPowB`): a pairing base `em(P, Q)` has the
    products of public scalars of `P` and `Q`. So the own component `em(hp(B), 'P')^(msk*ex)` of a
    session of `A` with `B` is corrupt only if `msk` or `ex` is, or `LtkRev(B)` is logged
    (`dhPartB_em_two`): the attacker knows `em(hp(B), 'P')^ex` and `em(hp(B), 'P')^msk`, not their
    product's power;
  * `kdf` is a key derivation (role `kdf`): its label is corrupt once a session that accepted the key
    revealed it (`revLabel`), or when all components of its argument are.
  A revealed key gives a session with the same `kdf` argument: the test, or a session whose `Sid` is
  the test's `Match`. Otherwise all three components are corrupt. Without a matching session, the own
  component gives `LtkRev(B)`, `EphkRev(test)` or `MskRev()`. With one (of scalar `m`, so the peer's
  point is `pmult(m, 'P')`), `pmult(test*m, 'P')` gives `EphkRev(test)` or `EphkRev(m)`, and the two
  pairing components `em(hp(B), 'P')^(msk*test)` and `em(hp(A), 'P')^(msk*m)` give the rest. The test
  session's `Match` actions are those of one rule instance (`match_same_event`, from `Linear` and the
  uniqueness of fresh values, as for NAXOS).

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` and
  `TraceDisjoint` (design document §17).
-/
import Distribution.examples.ake.bilinear.Chen_Kudla.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.BPLabels

open DY Tamarin
open Tamarin.Notation

namespace Chen_Kudla

#tamarin_proof_traces roles [("kdf", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## One instance per session -/

/-- **The `Match` actions of a session are those of one rule instance**: an initiator's (of `Init_2`,
    which consumes the linear `Init` fact of its ephemeral scalar, stored once) or a responder's (of
    `Resp_1`, which generates its ephemeral scalar). -/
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
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [KGC_Setup] at hact
    · simp [KGC_request] at hact
    · simp [Reveal_ltk] at hact
    · simp [Reveal_master_key] at hact
    · simp [Reveal_session_key] at hact
    · simp [Reveal_ephemeral_key] at hact
    · simp [Init_1] at hact
    · simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Match.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl4 : hs.length = 4 := by have := hstep.checks.1; simpa [Init_2] using this
      match hs, hl4 with
      | [h1, h2, h3, h4], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.Init σ.ex σ.A σ.B)), h1)
          (by simp [Init_2])
        obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hst
        rcases mem_rules hstep0.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [KGC_Setup, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
          | 1, _ => simp at hf
        · simp only [KGC_request, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
        · simp [Reveal_ltk] at hc
        · simp [Reveal_master_key] at hc
        · simp [Reveal_session_key] at hc
        · simp [Reveal_ephemeral_key] at hc
        · simp only [Init_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ =>
            simp only [List.getElem_cons_zero, Fact.Init.injEq] at hf
            refine .inr ⟨_, _, pre0, σ0, hs0, hri, by simp [Rule.instAt, mkInstance, Init_2, Prem.isLinear],
              hstep0, rfl, ?_⟩
            (rw [← hf.1]; try dsimp only [Init_1.ex]; rw [freshVec_get _ _ 0 (by decide)])
          | 1, _ => simp at hf
        · simp only [Init_2, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
        · simp only [Resp_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
          | 1, _ => simp at hf
    · simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Match.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      exact .inl ⟨pre, σ, hs, hstep, rfl, freshVec_get _ _ 0 (by decide)⟩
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

/-- The label of master keys: corrupt once `MskRev()` is logged. -/
def mskLabel : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user Action.MskRev)
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def mskUsage : Usage := { type := "CKMsk", tag := "", data := none }

/-- The label of an ephemeral scalar: corrupt once `EphkRev` of it is logged. -/
def ephLabel (x : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.EphkRev x))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ephUsage : Usage := { type := "CKEph", tag := "", data := none }

/-- The session `tid` accepted the key `k`. -/
def derived (tr : ExecTrace) (tid k : Bytes) : Prop :=
  ∃ j A B, ActionAt tr j (LAction.user (Action.Accept tid A B k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {tid k : Bytes} (h : derived tr1 tid k) :
    derived tr2 tid k :=
  let ⟨j, A, B, h⟩ := h; ⟨j, A, B, actionAt_later hle h⟩

/-- Corrupt once a session that accepted the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧ derived tr tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, hi, hd⟩ => ⟨tid, i, actionAt_later hle hi, derived_later hle hd⟩

/-- The base points with public scalars: `'P'`, and `hp(X)` once `LtkRev(X)` is logged. -/
def ptC (q : Bytes) : Label where
  IsCorrupt tr := q = pub "P" ∨ ∃ X, q = node "hp" [X] ∧ ∃ i, ActionAt tr i (LAction.user (Action.LtkRev X))
  isCorrupt_mono _ _ hle := fun h => h.imp id fun ⟨X, hq, i, h⟩ => ⟨X, hq, i, actionAt_later hle h⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ args := revLabel (node "kdf" args)
  ptPub := some (condPub ptC)
  dhPubB := bpPowB (condPub ptC) (fun _ f => Label.ofProp (DefaultPub f))

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

section Forms

variable [Bytes.Invariants.Def]

/-- A master key: its label and usage; a fresh value. -/
def mskOk (s : Bytes) (tr : ProofTrace) : Prop :=
  (s.Invariant tr ∧ s.label tr = mskLabel ∧ s.HasUsage mskUsage tr) ∧ isFresh s = true

/-- An ephemeral scalar: its label and usage; a fresh value. -/
def ephOk (x : Bytes) (tr : ProofTrace) : Prop :=
  (x.Invariant tr ∧ x.label tr = ephLabel x ∧ x.HasUsage ephUsage tr) ∧ isFresh x = true

/-- The point `pmult(x, 'P')`. -/
def ptOf (x : Bytes) : Bytes := node "pmult" [x, pub "P"]

/-- The long-term key `pmult(s, hp(X))` of `X`. -/
def ltkOf (s X : Bytes) : Bytes := node "pmult" [s, node "hp" [X]]

/-- The pairing power `em(hp(P), 'P')^(s*e)`. -/
def seOf (P s e : Bytes) : Bytes := node "exp" [emNode (node "hp" [P]) (pub "P"), mkMult [s, e]]

/-- The session key `kdf(<c1, c2, c3, I, R, X, Y>)`. -/
def keyOf (c1 c2 c3 I R X Y : Bytes) : Bytes := node "kdf" [⟪c1, c2, c3, I, R, X, Y⟫]

/-- The session string of the initiator (`init`) or the responder; the other role's is its `Match`. -/
def sidOf (init : Bool) (I R X Y : Bytes) : Bytes :=
  if init then ⟪pub "Init", I, R, X, Y⟫ else ⟪pub "Resp", R, I, X, Y⟫

/-- The session `tid` of the actor `Act` with the peer `Peer` accepted `k`: as initiator (`X` its
    point; first component its own `em(hp(R), mpk)^tid`) or as responder (`Y` its point; second
    component its own); its instance logs `Sid` and `Match` with its session strings. -/
def accOk (tid Act Peer k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ephOk tid tr ∧ ∃ (init : Bool) (I R X Y s s' : Bytes), mskOk s tr ∧ mskOk s' tr ∧
    (if init then Act = I ∧ Peer = R ∧ X = ptOf tid ∧
        k = keyOf (seOf R s tid) (mkEm (ltkOf s' I) Y) (mkPMult tid Y) I R X Y
     else Act = R ∧ Peer = I ∧ Y = ptOf tid ∧
        k = keyOf (mkEm (ltkOf s' R) X) (seOf I s tid) (mkPMult tid X) I R X Y) ∧
    LAction.user (Action.Sid tid (sidOf init I R X Y)) ∈ acts ∧
    LAction.user (Action.Match tid (sidOf (!init) I R X Y)) ∈ acts ∧
    ∀ s'', LAction.user (Action.Match tid s'') ∈ acts → s'' = sidOf (!init) I R X Y

/-- A session string names the session's own point. -/
def sidOk (tid sd : Bytes) (tr : ProofTrace) : Prop :=
  ephOk tid tr ∧ ∃ (init : Bool) (I R X Y : Bytes), sd = sidOf init I R X Y ∧
    (if init then X = ptOf tid else Y = ptOf tid)

end Forms

theorem mskOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {s : Bytes} (h : mskOk s tr1) : mskOk s tr2 :=
  ⟨lift3 hle h.1, h.2⟩

theorem ephOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {x : Bytes} (h : ephOk x tr1) : ephOk x tr2 :=
  ⟨lift3 hle h.1, h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .MSK s => mskOk s tr
    | .MPK p => ∃ s, p = ptOf s ∧ mskOk s tr
    | .LTK A sk => ∃ s, sk = ltkOf s A ∧ mskOk s tr
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "kdf" [x]) ∧ derived tr.erase tid k
    | .Ephk x => ephOk x tr
    | .Init x _ _ => ephOk x tr
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | MSK s => exact mskOk_later hle h
    | MPK p => obtain ⟨s, rfl, h⟩ := h; exact ⟨s, rfl, mskOk_later hle h⟩
    | LTK A sk => obtain ⟨s, rfl, h⟩ := h; exact ⟨s, rfl, mskOk_later hle h⟩
    | Sessk tid k =>
      obtain ⟨hk, hx, hd⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, derived_later he hd⟩
    | Ephk x => exact ephOk_later hle h
    | Init x A B => exact ephOk_later hle h

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Accept tid A B k => accOk tid A B k acts tr
    | .Sid tid sd => sidOk tid sd tr
    | _ => True

#tamarin_proof_trace_invariant

/-- The public powers by the base are closed under dropping known atoms (D210). -/
instance : Tamarin.DHDrop := ⟨fun _ _ => Tamarin.dhDropAt_bpPowB (fun _ _ => rfl) (condPub_down _)
  (fun _ _ _ hf hd => .inr (defaultPub_drop hf fun a ha => (hd a ha).1))⟩

/-- The public scalars of points and their pairings are closed (D153, D210). -/
instance : Tamarin.BPDrop := ⟨fun tr _ => .inr (Tamarin.bpDropAt_bpPowB rfl (fun _ _ => rfl) (condPub_down _) tr)⟩

#tamarin_proof_attacker_bp

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## Messages -/

theorem ek (xs : List Bytes) : app sig "kdf" xs = node "kdf" xs := app_free sig_known rfl (by decide)
theorem eh (xs : List Bytes) : app sig "hp" xs = node "hp" xs := app_free sig_known rfl (by decide)
theorem kdf_role : AppRoles.role "kdf" = some .kdf := rfl

theorem pub_view (hbd : BytesDisjoint) (s : String) : (pub s).view? AppF = none := hbd.app_lit _

theorem atom_of_fresh (hbd : BytesDisjoint) {x : Bytes} (h : isFresh x = true) : dhFactors x = [(x, 1)] :=
  dhFactors_of_none (view_of_fresh hbd h)

theorem one_of_fresh (hbd : BytesDisjoint) {x : Bytes} (h : isFresh x = true) : x ≠ node "one" [] :=
  ne_one_of_view (view_of_fresh hbd h)

theorem exp_eq (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp sig_dh x e
theorem em_eq (p q : Bytes) : em(p, q) = mkEm p q := app_em sig_dh sig_bp p q
theorem pm_eq (s p : Bytes) : pmult(s, p) = mkPMult s p := app_pmult sig_dh sig_bp s p

theorem mkMult_one_right {x : Bytes} (hx : dhFactors x = [(x, 1)]) : mkMult [x, node "one" []] = x := by
  have : mkMult [x, node "one" []] = mkMult [x] := mkMult_eq_of_fw fun a => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_one]
  rw [this, mkMult_atom hx]

theorem mkMult_one_left {x : Bytes} (hx : dhFactors x = [(x, 1)]) : mkMult [node "one" [], x] = x := by
  have : mkMult [node "one" [], x] = mkMult [x] := mkMult_eq_of_fw fun a => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_one, List.nil_append]
  rw [this, mkMult_atom hx]

theorem bpSplit_hp (X : Bytes) : bpSplit (node "hp" [X]) = (node "one" [], node "hp" [X]) := by
  simp [bpSplit, view_node]

/-- `pmult(s, 'P')` of a fresh `s`. -/
theorem pmult_P (hbd : BytesDisjoint) {s : Bytes} (hs : isFresh s = true) : pmult(s, pub "P") = ptOf s := by
  rw [pm_eq]; exact mkPMult_atom (atom_of_fresh hbd hs) (one_of_fresh hbd hs) (pub_view hbd "P")

/-- `pmult(s, hp(X))` of a fresh `s`. -/
theorem pmult_hp (hbd : BytesDisjoint) {s X : Bytes} (hs : isFresh s = true) : pmult(s, hp(X)) = ltkOf s X := by
  show app sig "pmult" [s, app sig "hp" [X]] = _
  rw [eh, app_pmult sig_dh sig_bp]
  unfold mkPMult
  rw [bpSplit_hp]
  simp only [mkMult_one_right (atom_of_fresh hbd hs), one_of_fresh hbd hs, ↓reduceIte]
  rfl

theorem ptOf_inj {x y : Bytes} (h : ptOf x = ptOf y) : x = y := by
  have := (node_inj h).2; simp only [List.cons.injEq, and_true] at this; exact this

theorem ltkOf_inj {s t X Y : Bytes} (h : ltkOf s X = ltkOf t Y) : s = t := by
  have := (node_inj h).2; simp only [List.cons.injEq, and_true] at this; exact this.1

theorem mkExp_em {args : List Bytes} {s : Bytes} (hs : s ≠ node "one" []) :
    mkExp (node "em" args) s = node "exp" [node "em" args, s] := by
  unfold mkExp; simp [hs, view_node]

theorem emNode_exp {p q s : Bytes} (hs : s ≠ node "one" []) :
    mkExp (emNode p q) s = node "exp" [emNode p q, s] := by
  unfold emNode; split <;> exact mkExp_em hs

/-- `em(hp(P), pmult(s, 'P'))^e = em(hp(P), 'P')^(s*e)`. -/
theorem se_eq (hbd : BytesDisjoint) {P s e : Bytes} (hs : isFresh s = true) (he : isFresh e = true) :
    mkExp (mkEm (node "hp" [P]) (ptOf s)) e = seOf P s e := by
  have h1 : mkEm (node "hp" [P]) (ptOf s) = node "exp" [emNode (node "hp" [P]) (pub "P"), s] := by
    unfold mkEm ptOf
    rw [bpSplit_hp, bpSplit_pmult]
    show mkExp (emNode (node "hp" [P]) (pub "P")) (mkMult [node "one" [], s]) = _
    rw [mkMult_one_left (atom_of_fresh hbd hs)]
    exact emNode_exp (one_of_fresh hbd hs)
  rw [h1, mkExp_exp (one_of_fresh hbd he) (mkMult_atoms_ne_one (atom_of_fresh hbd he) (atom_of_fresh hbd hs))]
  rfl

/-- `em(pmult(s, hp(P)), pmult(m, 'P')) = em(hp(P), 'P')^(s*m)`. -/
theorem em_pt (hbd : BytesDisjoint) {P s m : Bytes} (hs : isFresh s = true) (hm : isFresh m = true) :
    mkEm (ltkOf s P) (ptOf m) = seOf P s m := by
  unfold mkEm ltkOf ptOf
  rw [bpSplit_pmult, bpSplit_pmult]
  show mkExp (emNode (node "hp" [P]) (pub "P")) (mkMult [s, m]) = _
  exact emNode_exp (mkMult_atoms_ne_one (atom_of_fresh hbd hm) (atom_of_fresh hbd hs))

/-- `pmult(e, pmult(m, 'P')) = pmult(e*m, 'P')`. -/
theorem pmult_pt (hbd : BytesDisjoint) {e m : Bytes} (he : isFresh e = true) (hm : isFresh m = true) :
    mkPMult e (ptOf m) = node "pmult" [mkMult [e, m], pub "P"] := by
  unfold mkPMult ptOf
  rw [bpSplit_pmult]
  show (if mkMult [e, m] = node "one" [] then pub "P" else node "pmult" [mkMult [e, m], pub "P"]) = _
  rw [if_neg (mkMult_atoms_ne_one (atom_of_fresh hbd hm) (atom_of_fresh hbd he))]

theorem hp_ne_P (hbd : BytesDisjoint) (X : Bytes) : node "hp" [X] ≠ pub "P" := fun h => by
  have := pub_view hbd "P"; rw [← h, view_node] at this; cases this

theorem defaultPub_atom {x : Bytes} (hx : dhFactors x = [(x, 1)]) : DefaultPub x := by
  refine ⟨x, fun a ha => ?_⟩
  rw [fw_atomic hx] at ha ⊢
  by_cases h : x = a
  · subst h; simp
  · simp [h] at ha

theorem hp_publishable (X : Bytes) (tr : ProofTrace) (hX : isPub X = true) : (node "hp" [X]).Publishable tr :=
  node_publishable fun a ha => by
    simp only [List.mem_singleton] at ha; subst ha; exact isPub_publishable hX tr

/-- A point `pmult(x, 'P')` of a fresh scalar is publishable. -/
theorem pt_publishable (hbd : BytesDisjoint) {x : Bytes} {tr : ProofTrace} (hxi : x.Invariant tr)
    (hx : isFresh x = true) : (ptOf x).Publishable tr := by
  refine ⟨pmult_Invariant.2 ⟨hxi, (pub_publishable "P" tr).1⟩, ?_⟩
  unfold ptOf
  rw [pmult_label, pmultLabel_some rfl, Label.meet_canFlow]
  exact ⟨(pub_publishable "P" tr).2, fun _ _ _ => ⟨x, fun a ha => mem_dhAtoms_of_fw ha,
    .inr ⟨defaultPub_atom (atom_of_fresh hbd hx), .inl rfl⟩, fun a _ hne => absurd rfl hne⟩⟩

theorem mkPMult_Invariant' {s p : Bytes} {tr : ProofTrace} (hs : s.Invariant tr) (hp : p.Invariant tr) :
    (mkPMult s p).Invariant tr := by
  have h := bpSplit_Invariant hp
  unfold mkPMult
  rcases e : bpSplit p with ⟨t, q⟩
  rw [e] at h
  simp only
  split
  · exact h.2
  · refine pmult_Invariant.2 ⟨mkMult_Invariant fun a ha => ?_, h.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hs
    · exact h.1

theorem emNodeP_Invariant {P : Bytes} {tr : ProofTrace} (hP : isPub P = true) :
    (emNode (node "hp" [P]) (pub "P")).Invariant tr := by
  unfold emNode
  split
  · exact node_Invariant_other (shape_em _) fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (hp_publishable _ tr hP).1
      · exact (pub_publishable "P" tr).1
  · exact node_Invariant_other (shape_em _) fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (pub_publishable "P" tr).1
      · exact (hp_publishable _ tr hP).1

theorem se_Invariant {P s e : Bytes} {tr : ProofTrace} (hP : isPub P = true) (hs : s.Invariant tr)
    (he : e.Invariant tr) : (seOf P s e).Invariant tr := by
  refine exp_Invariant.2 ⟨emNodeP_Invariant hP, mkMult_Invariant fun a ha => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact hs
  · exact he

theorem key_Invariant {c1 c2 c3 I R X Y : Bytes} {tr : ProofTrace} (h1 : c1.Invariant tr) (h2 : c2.Invariant tr)
    (h3 : c3.Invariant tr) (hI : isPub I = true) (hR : isPub R = true) (hX : X.Invariant tr) (hY : Y.Invariant tr) :
    (keyOf c1 c2 c3 I R X Y).Invariant tr := by
  unfold keyOf
  rw [node_Invariant_kdf kdf_role (by decide)]
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  refine tuple_Invariant sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨h1, h2, h3, (isPub_publishable hI tr).1, (isPub_publishable hR tr).1, hX, hY⟩

theorem sidOf_inj {b b' : Bool} {I R X Y I' R' X' Y' : Bytes} (h : sidOf b I R X Y = sidOf b' I' R' X' Y') :
    b = b' ∧ I = I' ∧ R = R' ∧ X = X' ∧ Y = Y' := by
  cases b <;> cases b' <;> simp only [sidOf, Bool.false_eq_true, ↓reduceIte] at h <;>
    obtain ⟨h1, h2, h3, h4, h5⟩ := tuple5_inj h
  · exact ⟨rfl, h3, h2, h4, h5⟩
  · exact absurd h1 (pub_ne (by decide))
  · exact absurd h1 (pub_ne (by decide))
  · exact ⟨rfl, h2, h3, h4, h5⟩

/-! ## The rules keep the invariant -/

theorem setup_ok (hbd : BytesDisjoint) : RuleInvF KGC_Setup (fun _ _ => (fun _ => mskLabel, mskUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, KGC_Setup, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hf0 := (hfresh 0 (by decide)).1
  have hok : mskOk fr[0] tr' := ⟨lift3 hle (hfr 0 (by decide)), hf0⟩
  have hmpk : KGC_Setup.mpk σ fr = ptOf fr[0] := pmult_P hbd hf0
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [KGC_Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hok
    · exact ⟨fr[0], hmpk, hok⟩
  · intro m hm
    simp only [KGC_Setup, List.mem_singleton] at hm
    subst hm
    rw [hmpk]
    exact pt_publishable hbd hok.1.1 hf0⟩

theorem request_ok (hbd : BytesDisjoint) : RuleInv KGC_request (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.MSK σ.msk))) (by simp [KGC_request])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, KGC_request], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [KGC_request]⟩
  intro c hc
  simp only [KGC_request, List.mem_singleton] at hc
  subst hc
  exact ⟨σ.msk, pmult_hp hbd h1.2, mskOk_later hle h1⟩⟩

theorem reveal_ltk_ok (hbd : BytesDisjoint) : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.LTK σ.ID σ.skID))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨s, hsk, hs⟩ := hp
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  rw [hsk]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkRev σ.ID) (by simp [Reveal_ltk])
  have hs' := mskOk_later hle hs
  have hhp := hp_publishable σ.ID tr' hwf.1
  refine ⟨pmult_Invariant.2 ⟨hs'.1.1, hhp.1⟩, ?_⟩
  unfold ltkOf
  rw [pmult_label, pmultLabel_some rfl, Label.meet_canFlow]
  refine ⟨hhp.2, fun trL hleL _ => ⟨s, fun a ha => mem_dhAtoms_of_fw ha, .inr ?_, fun a _ hne => absurd rfl hne⟩⟩
  exact ⟨defaultPub_atom (atom_of_fresh hbd hs.2), .inr ⟨σ.ID, rfl, i, actionAt_later hleL hi⟩⟩⟩

theorem reveal_msk_ok : RuleInv Reveal_master_key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.MSK σ.msk))) (by simp [Reveal_master_key])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨⟨hl, hlab, -⟩, -⟩ := hp
  refine ⟨by simp [eventInv_mkInstance, Reveal_master_key, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_master_key], ?_⟩
  intro m hm
  simp only [Reveal_master_key, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.MskRev) (by simp [Reveal_master_key])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem reveal_ephk_ok : RuleInv Reveal_ephemeral_key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ephk σ.ex))) (by simp [Reveal_ephemeral_key])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨⟨hl, hlab, -⟩, -⟩ := hp
  refine ⟨by simp [eventInv_mkInstance, Reveal_ephemeral_key, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_ephemeral_key], ?_⟩
  intro m hm
  simp only [Reveal_ephemeral_key, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.EphkRev σ.ex) (by simp [Reveal_ephemeral_key])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem reveal_sessk_ok : RuleInv Reveal_session_key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sessk σ.ey σ.sessKey))) (by simp [Reveal_session_key])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨x, hx⟩, hd⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Reveal_session_key, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_session_key], ?_⟩
  intro m hm
  simp only [Reveal_session_key, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.SesskRev σ.ey) (by simp [Reveal_session_key])
  have he := Trace.erase.mono tr tr' hle
  rw [hx] at hd ⊢
  rw [node_label_kdf kdf_role (by decide)]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  left
  show (revLabel (node "kdf" [x])).IsCorrupt trL
  exact ⟨σ.ey, i, actionAt_later hleL hi, derived_later hleL (derived_later he hd)⟩⟩

theorem init1_ok (hbd : BytesDisjoint) :
    RuleInvF Init_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ _
  have hf0 := (hfresh 0 (by decide)).1
  have hok : ephOk fr[0] tr := ⟨hfr 0 (by decide), hf0⟩
  refine ⟨by simp [eventInv_mkInstance, Init_1], ?_⟩
  intro tr' hle _ _
  have hok' := ephOk_later hle hok
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hok'
    · exact hok'
  · intro m hm
    simp only [Init_1, List.mem_singleton] at hm
    subst hm
    show (pmult(fr[0], pub "P")).Publishable tr'
    rw [pmult_P hbd hf0]
    exact pt_publishable hbd hok'.1.1 hf0⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hA, hB, hs2f, hs1f, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init σ.ex σ.A σ.B))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.MPK (Init_2.mpk σ fr)))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨s2, hmpk, hs2⟩ := h2
  have hmpk' : Init_2.mpk σ fr = ptOf σ.s2 := pmult_P hbd hs2f
  obtain rfl := ptOf_inj (hmpk'.symm.trans hmpk)
  have h3 := hprems (Prem.persistent (LFact.user (Fact.LTK σ.A (Init_2.skA σ fr)))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨s1, hsk, hs1⟩ := h3
  have hsk' : Init_2.skA σ fr = ltkOf σ.s1 σ.A := pmult_hp hbd hs1f
  obtain rfl := ltkOf_inj (hsk'.symm.trans hsk)
  have h4 := hprems (Prem.linear (LFact.In σ.Y)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h4
  have hX : Init_2.X σ fr = ptOf σ.ex := pmult_P hbd h1.2
  have hkey : Init_2.sessKey σ fr = keyOf (seOf σ.B σ.s2 σ.ex) (mkEm (ltkOf σ.s1 σ.A) σ.Y) (mkPMult σ.ex σ.Y)
      σ.A σ.B (ptOf σ.ex) σ.Y := by
    show kdf(⟪em(hp(σ.B), Init_2.mpk σ fr) ^ₜ σ.ex, em(Init_2.skA σ fr, σ.Y), pmult(σ.ex, σ.Y), σ.A, σ.B,
      Init_2.X σ fr, σ.Y⟫) = _
    rw [hmpk', hsk', hX, ek, pm_eq, exp_eq, em_eq, em_eq, eh, se_eq hbd hs2f h1.2]
    rfl
  have hXp : (ptOf σ.ex).Publishable tr := pt_publishable hbd h1.1.1 h1.2
  have hki : (Init_2.sessKey σ fr).Invariant tr := by
    rw [hkey]
    exact key_Invariant (se_Invariant hB hs2.1.1 h1.1.1)
      (mkEm_Invariant (pmult_Invariant.2 ⟨hs1.1.1, (hp_publishable _ tr hA).1⟩) h4.1)
      (mkPMult_Invariant' h1.1.1 h4.1) hA hB hXp.1 h4.1
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨hki, h1, true, σ.A, σ.B, ptOf σ.ex, σ.Y, σ.s2, σ.s1, hs2, hs1, ⟨rfl, rfl, rfl, hkey⟩, ?_, ?_, ?_⟩
      · simp [Init_2, sidOf, hX]
      · simp [Init_2, sidOf, hX]
      · intro s' hs'
        simp [Init_2] at hs'
        rw [hs', hX]; rfl
    · exact ⟨h1, true, σ.A, σ.B, ptOf σ.ex, σ.Y, by rw [hX]; rfl, rfl⟩
    · trivial
  · intro tr' hle _ hlog
    refine ⟨?_, by simp [Init_2]⟩
    intro c hc
    simp only [Init_2, List.mem_singleton] at hc
    subst hc
    obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Accept σ.ex σ.A σ.B (Init_2.sessKey σ fr))
      (by simp [Init_2])
    exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hki, ⟨_, hkey⟩, i, _, _, hi⟩⟩

theorem resp1_ok (hbd : BytesDisjoint) :
    RuleInvF Resp_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  obtain ⟨hB, hmf, -, hA⟩ := hwf
  have hf0 := (hfresh 0 (by decide)).1
  have hok : ephOk fr[0] tr := ⟨hfr 0 (by decide), hf0⟩
  have h2 := hprems (Prem.persistent (LFact.user (Fact.LTK σ.B (Resp_1.skB σ fr)))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨s, hsk, hs⟩ := h2
  have hsk' : Resp_1.skB σ fr = ltkOf σ.msk σ.B := pmult_hp hbd hmf
  obtain rfl := ltkOf_inj (hsk'.symm.trans hsk)
  have h3 := hprems (Prem.linear (LFact.In σ.X)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h3
  have hmpk' : Resp_1.mpk σ fr = ptOf σ.msk := pmult_P hbd hmf
  have hY : Resp_1.Y σ fr = ptOf fr[0] := pmult_P hbd hf0
  have hkey : Resp_1.sessKey σ fr = keyOf (mkEm (ltkOf σ.msk σ.B) σ.X) (seOf σ.A σ.msk fr[0]) (mkPMult fr[0] σ.X)
      σ.A σ.B σ.X (ptOf fr[0]) := by
    show kdf(⟪em(Resp_1.skB σ fr, σ.X), em(hp(σ.A), Resp_1.mpk σ fr) ^ₜ fr[0], pmult(fr[0], σ.X), σ.A, σ.B, σ.X,
      Resp_1.Y σ fr⟫) = _
    rw [hmpk', hsk', hY, ek, pm_eq, exp_eq, em_eq, em_eq, eh, se_eq hbd hmf hf0]
    rfl
  have hYp : (ptOf fr[0]).Publishable tr := pt_publishable hbd hok.1.1 hf0
  have hki : (Resp_1.sessKey σ fr).Invariant tr := by
    rw [hkey]
    exact key_Invariant (mkEm_Invariant (pmult_Invariant.2 ⟨hs.1.1, (hp_publishable _ tr hB).1⟩) h3.1)
      (se_Invariant hA hs.1.1 hok.1.1) (mkPMult_Invariant' hok.1.1 h3.1) hA hB h3.1 hYp.1
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨hki, hok, false, σ.A, σ.B, σ.X, ptOf fr[0], σ.msk, σ.msk, hs, hs, ⟨rfl, rfl, rfl, hkey⟩, ?_, ?_, ?_⟩
      · simp [Resp_1, sidOf, hY]
      · simp [Resp_1, sidOf, hY]
      · intro s' hs'
        simp [Resp_1] at hs'
        rw [hs', hY]; rfl
    · exact ⟨hok, false, σ.A, σ.B, σ.X, ptOf fr[0], by rw [hY]; rfl, rfl⟩
    · trivial
  · intro tr' hle _ hlog
    have hok' := ephOk_later hle hok
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have hi := actionAt_of_loggedAt hlog (a := Action.Accept fr[0] σ.B σ.A (Resp_1.sessKey σ fr))
          (by simp [Resp_1]; rfl)
        exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hki, ⟨_, hkey⟩, _, _, _, hi⟩
      · exact hok'
    · intro m hm
      simp only [Resp_1, List.mem_singleton] at hm
      subst hm
      rw [hY]
      exact pt_publishable hbd hok'.1.1 hf0⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, setup_ok hbd⟩
  · exact ⟨_, (request_ok hbd).toF⟩
  · exact ⟨_, (reveal_ltk_ok hbd).toF⟩
  · exact ⟨_, reveal_msk_ok.toF⟩
  · exact ⟨_, reveal_sessk_ok.toF⟩
  · exact ⟨_, reveal_ephk_ok.toF⟩
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, (init2_ok hbd).toF⟩
  · exact ⟨_, resp1_ok hbd⟩

/-! ## The lemma -/

theorem msk_rev {T : ProofTrace} {j : Nat} {s : Bytes} {E : ExecTrace} (h1 : mskOk s (T.prefix j))
    (h : (s.label T).IsCorrupt E) : ∃ i, ActionAt E i (LAction.user Action.MskRev) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h1.1.1), h1.1.2.1] at h; exact h

theorem eph_rev {T : ProofTrace} {j : Nat} {x : Bytes} {E : ExecTrace} (h1 : ephOk x (T.prefix j))
    (h : (x.label T).IsCorrupt E) : ∃ i, ActionAt E i (LAction.user (Action.EphkRev x)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h1.1.1), h1.1.2.1] at h; exact h

/-- **The pairing power `em(hp(P), 'P')^(s*e)` is corrupt only if `s` or `e` is, or the long-term key of
    `P` was revealed** (the base-aware rule, D210): the public powers of the base `em(hp(P), 'P')`
    are the products of a public scalar of `hp(P)` (none unless `LtkRev(P)`) and one of `'P'` (one
    atom), and `s*e` has two. -/
theorem se_corrupt (hbd : BytesDisjoint) {T : ProofTrace} {E : ExecTrace} {P s e : Bytes} {j j' : Nat}
    (hs : mskOk s (T.prefix j)) (he : ephOk e (T.prefix j')) (h : ((seOf P s e).label T).IsCorrupt E) :
    (∃ i, ActionAt E i (LAction.user Action.MskRev)) ∨ (∃ i, ActionAt E i (LAction.user (Action.EphkRev e))) ∨
      ∃ i, ActionAt E i (LAction.user (Action.LtkRev P)) := by
  unfold seOf at h
  have hd := (exp_corrupt_iff.1 h).2
  have hpt : ∀ f, ((condPub ptC) (node "hp" [P]) f).IsCorrupt E →
      ∃ i, ActionAt E i (LAction.user (Action.LtkRev P)) := by
    rintro f ⟨-, hc | ⟨X, hX, i, hi⟩⟩
    · exact absurd hc (hp_ne_P hbd P)
    · have := (node_inj hX).2; simp only [List.cons.injEq, and_true] at this; subst this; exact ⟨i, hi⟩
  have hPd : ∀ r f, ((condPub ptC) r f).IsCorrupt E → DefaultPub f := fun _ _ h => h.1
  have hx := atom_of_fresh hbd hs.2
  have hy := atom_of_fresh hbd he.2
  unfold emNode at hd
  split at hd
  · rcases dhPartB_em_two (fun _ _ => rfl) hPd (fw_mkMult2 s e) hx hy hd with h' | h' | ⟨⟨f, -, hc⟩, -⟩
    · exact .inl (msk_rev hs h')
    · exact .inr (.inl (eph_rev he h'))
    · exact .inr (.inr (hpt f hc))
  · rcases dhPartB_em_two (fun _ _ => rfl) hPd (fw_mkMult2 s e) hx hy hd with h' | h' | ⟨-, ⟨f, -, hc⟩⟩
    · exact .inl (msk_rev hs h')
    · exact .inr (.inl (eph_rev he h'))
    · exact .inr (.inr (hpt f hc))

/-- **The point `pmult(e*m, 'P')` is corrupt only if `e` or `m` is** (the public scalars of `'P'` have
    one atom). -/
theorem ee_corrupt (hbd : BytesDisjoint) {T : ProofTrace} {E : ExecTrace} {e m : Bytes} {j j' : Nat}
    (he : ephOk e (T.prefix j)) (hm : ephOk m (T.prefix j'))
    (h : ((node "pmult" [mkMult [e, m], pub "P"]).label T).IsCorrupt E) :
    (∃ i, ActionAt E i (LAction.user (Action.EphkRev e))) ∨ ∃ i, ActionAt E i (LAction.user (Action.EphkRev m)) := by
  rw [pmult_label, pmultLabel_some rfl, Label.isCorrupt_meet] at h
  rcases ptPart_corrupt_two (Q := (condPub ptC) (pub "P")) (fun _ h => h.1) (fw_mkMult2 e m) (atom_of_fresh hbd he.2) (atom_of_fresh hbd hm.2)
    h.2 with h' | h'
  · exact .inl (eph_rev he h')
  · exact .inr (eph_rev hm h')

/-- **`key_secrecy_ephemeral_no_WPFS`**, proven with Bob DyLean's methodology: a known session key was
    revealed by a session with the same `kdf` argument (the test, or a session whose `Sid` is the test's
    `Match`), or all components are corrupt: the own `em(hp(B), 'P')^(msk*test)` gives `LtkRev(B)`,
    `EphkRev(test)` or `MskRev()`; with a matching session of scalar `m`, `pmult(test*m, 'P')` gives
    `EphkRev(test)` or `EphkRev(m)`, and `em(hp(A), 'P')^(msk*m)` the rest of the eCK-style conditions. -/
theorem key_secrecy_ephemeral_no_WPFS_proof : key_secrecy_ephemeral_no_WPFS := by
  have hbd : BytesDisjoint := bytes_disjoint
  have hdj : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin _ i1 i2 test A B k ⟨hi, hK⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hacc : accOk test A B k ri.actions (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, hex, init, I, R, X, Y, s, s', hs, hs', hcase, -, hmatchm, hmuniq⟩ := hacc
  have hM : ActionAt trP.erase i1 (LAction.user (Action.Match test (sidOf (!init) I R X Y))) := ⟨ri, hri, hmatchm⟩
  -- a matching session matches the test's own `Match`: its point is the test's peer point
  have hms : ∀ m i3 i4 sd, ActionAt trP.erase i3 (LAction.user (Action.Sid m sd)) →
      ActionAt trP.erase i4 (LAction.user (Action.Match test sd)) →
      ephOk m (trP.prefix i3) ∧ (if init then Y = ptOf m else X = ptOf m) := by
    intro m i3 i4 sd h3 h4
    obtain rfl := match_same_event hdj h hlin h4 hM
    obtain ⟨r4, hr4, hm4⟩ := h4
    obtain rfl := eventLoggedAt_unique hr4 hri
    obtain rfl := hmuniq _ hm4
    obtain ⟨r3, hr3, hm3⟩ := h3
    have hsid : sidOk m _ (trP.prefix i3) := Trace.eventInv_of_eventLoggedAt r3 i3 trP hinv hr3 _ hm3
    obtain ⟨hmOk, init3, I3, R3, X3, Y3, he, hown⟩ := hsid
    obtain ⟨hb, h1, h2, h3, h4⟩ := sidOf_inj he
    refine ⟨hmOk, ?_⟩
    rw [h3, h4]
    cases init <;> simp only [Bool.not_false, Bool.not_true] at hb <;> subst hb <;> simpa using hown
  -- the test's own point
  have hownT : if init then X = ptOf test else Y = ptOf test := by
    cases init
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcase ⊢; exact hcase.2.2.1
    · simp only [↓reduceIte] at hcase ⊢; exact hcase.2.2.1
  -- the components: the own pairing power, the peer's pairing, and the point `pmult(test, Pt)`
  have hview : ∃ c1 c2 Pt, k = keyOf c1 c2 (mkPMult test Pt) I R X Y ∧ seOf B s test ∈ [c1, c2] ∧
      mkEm (ltkOf s' A) Pt ∈ [c1, c2] ∧ (if init then Pt = Y else Pt = X) := by
    cases init
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcase ⊢
      obtain ⟨hA, hB, -, hk⟩ := hcase
      exact ⟨_, _, X, hk, by rw [hB]; simp, by rw [hA]; simp, rfl⟩
    · simp only [↓reduceIte] at hcase ⊢
      obtain ⟨hA, hB, -, hk⟩ := hcase
      exact ⟨_, _, Y, hk, by rw [hB]; simp, by rw [hA]; simp, rfl⟩
  obtain ⟨c1, c2, Pt, hk, hc_own, hc_peer, hPt⟩ := hview
  -- the key is known, so its label is corrupt
  obtain ⟨hki, hkc⟩ := known_corrupt hinv hK
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), hk] at hkc
  unfold keyOf at hkc
  rcases kdf_corrupt kdf_role (by decide) hkc with ⟨tid, n, hn, j', A', B', hj'⟩ | hargs
  · -- a session `tid` that accepted the key revealed it: the test, or a matching session
    obtain ⟨ri', hri', hm'⟩ := hj'
    have hacc' : accOk tid A' B' _ ri'.actions (trP.prefix j') :=
      Trace.eventInv_of_eventLoggedAt ri' j' trP hinv hri' _ hm'
    obtain ⟨-, -, init', I', R', X', Y', t1, t2, -, -, hcase', hsid', -, -⟩ := hacc'
    have hSid : ActionAt trP.erase j' (LAction.user (Action.Sid tid (sidOf init' I' R' X' Y'))) := ⟨ri', hri', hsid'⟩
    have hboth : (if init' then X' = ptOf tid else Y' = ptOf tid) ∧
        ∃ d1 d2 d3, node "kdf" [⟪c1, c2, mkPMult test Pt, I, R, X, Y⟫] = keyOf d1 d2 d3 I' R' X' Y' := by
      revert hcase'
      cases init' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro hc <;>
        exact ⟨hc.2.2.1, _, _, _, hc.2.2.2⟩
    obtain ⟨hown', d1, d2, d3, hk'⟩ := hboth
    have ha := (node_inj hk').2
    simp only [List.cons.injEq, and_true] at ha
    have ht := tuple_inj sig_known rfl (by simp) ha
    simp only [List.cons.injEq, and_true] at ht
    obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := ht
    cases init <;> cases init' <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hownT hown' hM hSid
    · left
      have := ptOf_inj (hown'.symm.trans hownT)
      subst this
      exact ⟨n, hn⟩
    · right; right; left
      exact ⟨tid, j', i1, _, ⟨hSid, hM⟩, .inl ⟨n, hn⟩⟩
    · right; right; left
      exact ⟨tid, j', i1, _, ⟨hSid, hM⟩, .inl ⟨n, hn⟩⟩
    · left
      have := ptOf_inj (hown'.symm.trans hownT)
      subst this
      exact ⟨n, hn⟩
  · -- all components of the argument are corrupt
    have hm := hargs _ (List.mem_singleton.2 rfl)
    have hcomp : ∀ c ∈ [c1, c2], (c.label trP).IsCorrupt trP.erase := fun c hc =>
      tuple_corrupt sig_known rfl hm c (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
        rcases hc with h | h <;> simp [h])
    have hSE := hcomp _ hc_own
    have hSP := hcomp _ hc_peer
    have hEE := tuple_corrupt sig_known rfl hm (mkPMult test Pt) (by simp)
    have hown := se_corrupt hbd hs hex hSE
    by_cases hmatch : ∃ matching i3 i4 sid, ActionAt trP.erase i3 (LAction.user (Action.Sid matching sid)) ∧
        ActionAt trP.erase i4 (LAction.user (Action.Match test sid))
    · -- a matching session of scalar `m`: the peer's point is `pmult(m, 'P')`
      obtain ⟨m, i3, i4, sd, h3, h4⟩ := hmatch
      obtain ⟨hmOk, hPm⟩ := hms m i3 i4 sd h3 h4
      have hPt' : Pt = ptOf m := by
        cases init
        · simp only [Bool.false_eq_true, ↓reduceIte] at hPt hPm; rw [hPt, hPm]
        · simp only [↓reduceIte] at hPt hPm; rw [hPt, hPm]
      rw [hPt', em_pt hbd hs'.2 hmOk.2] at hSP
      rw [hPt', pmult_pt hbd hex.2 hmOk.2] at hEE
      have hpeer := se_corrupt hbd hs' hmOk hSP
      have hee := ee_corrupt hbd hex hmOk hEE
      right; right; left
      refine ⟨m, i3, i4, sd, ⟨h3, h4⟩, .inr ?_⟩
      by_cases em : ∃ i5, ActionAt trP.erase i5 (LAction.user (Action.EphkRev m))
      · by_cases et : ∃ i5, ActionAt trP.erase i5 (LAction.user (Action.EphkRev test))
        · exact .inr (.inl ⟨em, et⟩)
        · rcases hown with h' | h' | h'
          · exact .inl ⟨.inr h', em⟩
          · exact absurd h' et
          · exact .inl ⟨.inl h', em⟩
      · rcases hee with et | h'
        · rcases hpeer with h' | h' | h'
          · exact .inr (.inr ⟨.inr h', et⟩)
          · exact absurd h' em
          · exact .inr (.inr ⟨.inl h', et⟩)
        · exact absurd h' em
    · -- no matching session: the own component gives a reveal
      right; right; right
      refine ⟨hmatch, ?_⟩
      rcases hown with h' | h' | h'
      · exact .inr (.inr h')
      · exact .inr (.inl h')
      · exact .inl h'

end Chen_Kudla

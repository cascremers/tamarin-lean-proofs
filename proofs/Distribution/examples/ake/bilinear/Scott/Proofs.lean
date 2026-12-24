/-
  Design document §14 item 33 (bilinear pairing, D153, D210, D218) and §16: `key_secrecy` of
  `examples/ake/bilinear/Scott.spthy` (Scott's identity-based key exchange, MTI-C0 like), proven with
  Bob DyLean's methodology.

  The protocol: the key generation center creates master keys `msk` (`!MSK`) and gives each agent `ID`
  the key `pmult(msk, hp(ID))` (`!LTK`). The initiator `A` sends `X = em(hp(A), hp(B))^(s*~ex)` (with `s`
  the master key of its long-term key), stores `Init(~ex, A, B, X)` and logs nothing; on `Y` it accepts
  `kdf(<Y^~ex, A, B, X, Y>)`. The responder `B` receives `X`, sends `Y = em(hp(A), hp(B))^(s*~ey)` and
  accepts `kdf(<X^~ey, A, B, X, Y>)`.

  The labels, usages and predicates:
  * a master key is corrupt once `MskRev()` is logged; the ephemeral exponents are secret (the theory
    has no ephemeral reveal), and their usage records the session: the initiator `I`, the responder `R`,
    the master key `s` of the actor's long-term key, and the role;
  * points (`AppPreds.ptPub`, D153): the public scalars of the base point `hp(X)` are the master keys
    (stored `!MSK`) once `LtkRev(X)` is logged (`mskPub`), as `Reveal_ltk` sends `pmult(msk, hp(X))`;
  * powers by their base (`AppPreds.dhPubB`, D210): a pairing base `em(P, Q)` has the products of
    public scalars of `P` and `Q` (`bpPowB`), joined with the exponents of the powers that sessions
    sent (`sentLabel`): an initiator's `X`, named by its stored state fact `Init(~ex, A, B, X)`, and a
    responder's `Y`, named by its `Sid`; and these exponents without the master key once `MskRev()`
    is logged (`ownExp`). The initiator's `Init_1` logs no action, so its `X` is public only once its
    state fact is stored: `Init_1`'s obligation checks its output after its conclusions are stored
    (`RuleInvS`, D218, `TamarinDyLean/ProtocolProofs/TraceInvS.lean`). Other bases have no public powers;
  * `kdf` is a key derivation (role `kdf`): its label is corrupt once a session that accepted the key
    revealed it (`revLabel`), or when all components of its argument are.

  A public power of a pairing base that has an ephemeral exponent is the power its session sent, on the
  session's base `em(hp(I), hp(R))` (`eph_in_pub`). A revealed key gives a session with the same `kdf`
  argument: the test itself or a matching session. Otherwise the first component `V^test` is corrupt:
  with a matching session, `V` is the peer's power `em(hp(I), hp(R))^(s'*m)`, and `V^test` has two
  ephemeral exponents, which no public power has (`match_secret`); without one, `V^test` gives
  `MskRev()`, `LtkRev(I)` or `LtkRev(R)` (`own_corrupt`): the public power of `V^test` is the test's own
  `X` (or `Y`), and `V = em(hp(I), hp(R))^(s*…)` needs `s` or a public scalar of `hp(I)` or `hp(R)`.
  `V` is not `DH_neutral` (the restriction `notneutral`; `DH_neutral^test` would be public).
  The test session's `Match` actions are those of one rule instance (`match_same_event`, from `Linear`
  and the uniqueness of fresh values, as for NAXOS and Chen–Kudla). The proof does not need the case of
  a single `KGCSetup`.

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` and
  `TraceDisjoint` (design document §17).
-/
import Distribution.examples.ake.bilinear.Scott.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.BPLabels
import TamarinDyLean.ProtocolProofs.TraceInvS

open DY Tamarin
open Tamarin.Notation

namespace Scott

#tamarin_proof_traces roles [("kdf", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## One instance per session -/

/-- **The `Match` actions of a session are those of one rule instance**: an initiator's (of `Init_2`,
    which consumes the linear `Init` fact of its ephemeral exponent, stored once) or a responder's (of
    `Resp_1`, which generates its ephemeral exponent). -/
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
    · simp [KGC_Setup] at hact
    · simp [KGC_request] at hact
    · simp [Reveal_ltk] at hact
    · simp [Reveal_master_key] at hact
    · simp [Reveal_session_key] at hact
    · simp [Init_1] at hact
    · simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Match.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl2 : hs.length = 2 := by have := hstep.checks.1; simpa [Init_2] using this
      match hs, hl2 with
      | [h1, h2], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.Init σ.ex σ.A σ.B σ.X)), h1)
          (by simp [Init_2])
        obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hst
        rcases mem_rules hstep0.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [KGC_Setup, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
        · simp only [KGC_request, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
        · simp [Reveal_ltk] at hc
        · simp [Reveal_master_key] at hc
        · simp [Reveal_session_key] at hc
        · simp only [Init_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ =>
            simp only [List.getElem_cons_zero, Fact.Init.injEq] at hf
            refine .inr ⟨_, _, pre0, σ0, hs0, hri, by simp [Rule.instAt, mkInstance, Init_2, Prem.isLinear],
              hstep0, rfl, ?_⟩
            (rw [← hf.1]; try dsimp only [Init_1.ex]; rw [freshVec_get _ _ 0 (by decide)])
        · simp only [Init_2, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
        · simp only [Resp_1, List.length_cons, List.length_nil] at hc hf
          match c, hc with
          | 0, _ => simp at hf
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

/-! ## Labels, usages and the public powers -/

/-- The label of master keys: corrupt once `MskRev()` is logged (any master key: `MskRev()` names none). -/
def mskLabel : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user Action.MskRev)
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def mskUsage : Usage := { type := "ScottMsk", tag := "", data := none }

/-- The usage of an ephemeral exponent of the session between the initiator `I` and the responder `R`
    whose actor's long-term key has the master key `s`, of the initiator (`init`) or the responder. -/
def ephUsage (init : Bool) (I R s : Bytes) : Usage :=
  { type := if init then "ScottEphI" else "ScottEphR", tag := "", data := some (node "eph" [I, R, s]) }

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

/-- A base point `hp(X)` of an agent `X` whose long-term key was revealed. -/
def ltkPt (q : Bytes) : Label where
  IsCorrupt tr := ∃ X, q = node "hp" [X] ∧ ∃ i, ActionAt tr i (LAction.user (Action.LtkRev X))
  isCorrupt_mono _ _ hle := fun ⟨X, hq, i, h⟩ => ⟨X, hq, i, actionAt_later hle h⟩

/-- **The public scalars of a base point `q`**: a stored master key `z` (exponent `1`), once `ltkPt q`
    (`Reveal_ltk` sends `pmult(msk, hp(X))`). -/
def mskPub (q f : Bytes) : Label where
  IsCorrupt tr := (∃ z, Stored tr (Fact.MSK z) ∧ ∀ a, fw (dhFactors f) a ≠ 0 → a = z ∧ fw (dhFactors f) a = 1) ∧
    (ltkPt q).IsCorrupt tr
  isCorrupt_mono _ _ hle := fun ⟨⟨z, hz, h⟩, hc⟩ => ⟨⟨z, hz.later hle, h⟩, (ltkPt q).isCorrupt_mono _ _ hle hc⟩

/-- `f` is the exponent `f0` of a power that the session of the ephemeral exponent `x` sent, or `f0` with
    other atoms than `x` dropped, once `MskRev()` is logged. -/
def ownExp (tr : ExecTrace) (x f0 f : Bytes) : Prop :=
  (∀ a, fw (dhFactors f) a = fw (dhFactors f0) a) ∨
  ((∃ i, ActionAt tr i (LAction.user Action.MskRev)) ∧ fw (dhFactors f) x = fw (dhFactors f0) x ∧
    ∀ a, fw (dhFactors f) a ≠ fw (dhFactors f0) a → fw (dhFactors f) a = 0)

theorem ownExp_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {x f0 f : Bytes} (h : ownExp tr1 x f0 f) :
    ownExp tr2 x f0 f :=
  h.imp id fun ⟨⟨i, hi⟩, h1, h2⟩ => ⟨⟨i, actionAt_later hle hi⟩, h1, h2⟩

/-- The session of the ephemeral exponent `x` sent the power `b^f0`: an initiator's `X`, named by its
    stored state fact `Init(x, A, B, X)`, or a responder's `Y`, named by its `Sid`. -/
def sentPow (tr : ExecTrace) (x b f0 : Bytes) : Prop :=
  (∃ A B, Stored tr (Fact.Init x A B (node "exp" [b, f0]))) ∨
  (∃ i B A X, ActionAt tr i (LAction.user (Action.Sid x ⟪pub "Resp", B, A, X, node "exp" [b, f0]⟫)))

theorem sentPow_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {x b f0 : Bytes} (h : sentPow tr1 x b f0) :
    sentPow tr2 x b f0 :=
  h.imp (fun ⟨A, B, h⟩ => ⟨A, B, h.later hle⟩) fun ⟨i, B, A, X, h⟩ => ⟨i, B, A, X, actionAt_later hle h⟩

/-- **The public powers that sessions sent** (D69, D210): the exponents `f` of the powers `b^f0` that a
    session sent (`sentPow`), as `ownExp` allows. -/
def sentLabel (b f : Bytes) : Label where
  IsCorrupt tr := ∃ x f0, sentPow tr x b f0 ∧ ownExp tr x f0 f
  isCorrupt_mono _ _ hle := fun ⟨x, f0, h1, h2⟩ => ⟨x, f0, sentPow_later hle h1, ownExp_later hle h2⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ args := revLabel (node "kdf" args)
  ptPub := some mskPub
  dhPubB b f := (bpPowB mskPub (fun _ _ => Label.secret) b f).join (sentLabel b f)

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

/-- An ephemeral exponent `x` of the session (`init`: of the initiator) between `I` and `R`, whose actor's
    long-term key has the master key `s`: secret, with its usage; a fresh value. -/
def ephOk (init : Bool) (I R s x : Bytes) (tr : ProofTrace) : Prop :=
  (x.Invariant tr ∧ x.label tr = Label.secret ∧ x.HasUsage (ephUsage init I R s) tr) ∧ isFresh x = true ∧
    mskOk s tr

/-- The long-term key `pmult(s, hp(X))` of `X`. -/
def ltkOf (s X : Bytes) : Bytes := node "pmult" [s, node "hp" [X]]

/-- The power `em(hp(I), hp(R))^(s*x)` that the session of `x` sends. -/
def powOf (I R s x : Bytes) : Bytes := node "exp" [emNode (node "hp" [I]) (node "hp" [R]), mkMult [s, x]]

/-- The session key `kdf(<c, I, R, X, Y>)`. -/
def keyOf (c I R X Y : Bytes) : Bytes := node "kdf" [⟪c, I, R, X, Y⟫]

/-- The session string of the initiator (`init`) or the responder; the other role's is its `Match`. -/
def sidOf (init : Bool) (I R X Y : Bytes) : Bytes :=
  if init then ⟪pub "Init", I, R, X, Y⟫ else ⟪pub "Resp", R, I, X, Y⟫

/-- The session `tid` of the actor `Act` with the peer `Peer` accepted `k`: as initiator (`X` its power,
    `Y` publishable, the first component `Y^tid`) or as responder (`Y` its power); its instance logs
    `Sid` and `Match` with its session strings, and `NotNeutral` of the peer's value. -/
def accOk (tid Act Peer k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ (init : Bool) (I R s X Y : Bytes), ephOk init I R s tid tr ∧
    (if init then Act = I ∧ Peer = R ∧ X = powOf I R s tid ∧ Y.Publishable tr ∧ k = keyOf (mkExp Y tid) I R X Y
     else Act = R ∧ Peer = I ∧ Y = powOf I R s tid ∧ X.Publishable tr ∧ k = keyOf (mkExp X tid) I R X Y) ∧
    LAction.user (Action.Sid tid (sidOf init I R X Y)) ∈ acts ∧
    LAction.user (Action.Match tid (sidOf (!init) I R X Y)) ∈ acts ∧
    LAction.user (Action.NotNeutral (if init then Y else X)) ∈ acts ∧
    ∀ s'', LAction.user (Action.Match tid s'') ∈ acts → s'' = sidOf (!init) I R X Y

/-- A session string names the session's own power. -/
def sidOk (tid sd : Bytes) (tr : ProofTrace) : Prop :=
  ∃ (init : Bool) (I R s X Y : Bytes), sd = sidOf init I R X Y ∧ ephOk init I R s tid tr ∧
    (if init then X = powOf I R s tid else Y = powOf I R s tid)

end Forms

theorem mskOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {s : Bytes} (h : mskOk s tr1) : mskOk s tr2 :=
  ⟨lift3 hle h.1, h.2⟩

theorem ephOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {init : Bool} {I R s x : Bytes}
    (h : ephOk init I R s x tr1) : ephOk init I R s x tr2 :=
  ⟨lift3 hle h.1, h.2.1, mskOk_later hle h.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .MSK s => mskOk s tr
    | .LTK A sk => ∃ s, sk = ltkOf s A ∧ mskOk s tr ∧ Stored tr.erase (Fact.MSK s)
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "kdf" [x]) ∧ derived tr.erase tid k
    | .Init x A B X => ∃ s, ephOk true A B s x tr ∧ X = powOf A B s x
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | MSK s => exact mskOk_later hle h
    | LTK A sk => obtain ⟨s, rfl, h, hs⟩ := h; exact ⟨s, rfl, mskOk_later hle h, hs.later he⟩
    | Sessk tid k =>
      obtain ⟨hk, hx, hd⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, derived_later he hd⟩
    | Init x A B X => obtain ⟨s, h, hX⟩ := h; exact ⟨s, ephOk_later hle h, hX⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Accept tid A B k => accOk tid A B k acts tr
    | .Sid tid sd => sidOk tid sd tr
    | _ => True

#tamarin_proof_trace_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## Values -/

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

/-- `pmult(s, hp(X))` of a fresh `s`. -/
theorem pmult_hp (hbd : BytesDisjoint) {s X : Bytes} (hs : isFresh s = true) : pmult(s, hp(X)) = ltkOf s X := by
  show app sig "pmult" [s, app sig "hp" [X]] = _
  rw [eh, app_pmult sig_dh sig_bp]
  unfold mkPMult
  rw [bpSplit_hp]
  simp only [mkMult_one_right (atom_of_fresh hbd hs), one_of_fresh hbd hs, ↓reduceIte]
  rfl

theorem ltkOf_inj {s t X Y : Bytes} (h : ltkOf s X = ltkOf t Y) : s = t := by
  have := (node_inj h).2; simp only [List.cons.injEq, and_true] at this; exact this.1

theorem mkExp_em {args : List Bytes} {s : Bytes} (hs : s ≠ node "one" []) :
    mkExp (node "em" args) s = node "exp" [node "em" args, s] := by
  unfold mkExp; simp [hs, view_node]

theorem emNode_exp {p q s : Bytes} (hs : s ≠ node "one" []) :
    mkExp (emNode p q) s = node "exp" [emNode p q, s] := by
  unfold emNode; split <;> exact mkExp_em hs

/-- The initiator's `em(pmult(s, hp(A)), hp(B)) = em(hp(A), hp(B))^s`. -/
theorem em_init (hbd : BytesDisjoint) {s A B : Bytes} (hs : isFresh s = true) :
    mkEm (ltkOf s A) (node "hp" [B]) = node "exp" [emNode (node "hp" [A]) (node "hp" [B]), s] := by
  unfold mkEm ltkOf
  rw [bpSplit_hp, bpSplit_pmult]
  show mkExp (emNode (node "hp" [A]) (node "hp" [B])) (mkMult [s, node "one" []]) = _
  rw [mkMult_one_right (atom_of_fresh hbd hs)]
  exact emNode_exp (one_of_fresh hbd hs)

/-- The responder's `em(hp(A), pmult(s, hp(B))) = em(hp(A), hp(B))^s`. -/
theorem em_resp (hbd : BytesDisjoint) {s A B : Bytes} (hs : isFresh s = true) :
    mkEm (node "hp" [A]) (ltkOf s B) = node "exp" [emNode (node "hp" [A]) (node "hp" [B]), s] := by
  unfold mkEm ltkOf
  rw [bpSplit_hp, bpSplit_pmult]
  show mkExp (emNode (node "hp" [A]) (node "hp" [B])) (mkMult [node "one" [], s]) = _
  rw [mkMult_one_left (atom_of_fresh hbd hs)]
  exact emNode_exp (one_of_fresh hbd hs)

/-- `(em(hp(I), hp(R))^s)^x = em(hp(I), hp(R))^(s*x)`. -/
theorem pow_eq (hbd : BytesDisjoint) {I R s x : Bytes} (hs : isFresh s = true) (hx : isFresh x = true) :
    mkExp (node "exp" [emNode (node "hp" [I]) (node "hp" [R]), s]) x = powOf I R s x :=
  mkExp_exp (one_of_fresh hbd hx) (mkMult_atoms_ne_one (atom_of_fresh hbd hx) (atom_of_fresh hbd hs))

theorem fw_two {s x : Bytes} (hs : dhFactors s = [(s, 1)]) (hx : dhFactors x = [(x, 1)]) (a : Bytes) :
    fw (dhFactors (mkMult [s, x])) a = (if s = a then 1 else 0) + (if x = a then 1 else 0) := by
  rw [fw_mkMult2, fw_atomic hs, fw_atomic hx]

theorem hp_publishable (X : Bytes) (tr : ProofTrace) (hX : isPub X = true) : (node "hp" [X]).Publishable tr :=
  node_publishable fun a ha => by
    simp only [List.mem_singleton] at ha; subst ha; exact isPub_publishable hX tr

theorem emNode_publishable {I R : Bytes} {tr : ProofTrace} (hI : isPub I = true) (hR : isPub R = true) :
    (emNode (node "hp" [I]) (node "hp" [R])).Publishable tr := by
  unfold emNode
  split
  · exact node_publishable fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hp_publishable _ tr hI
      · exact hp_publishable _ tr hR
  · exact node_publishable fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hp_publishable _ tr hR
      · exact hp_publishable _ tr hI

theorem powOf_Invariant {I R s x : Bytes} {tr : ProofTrace} (hI : isPub I = true) (hR : isPub R = true)
    (hs : s.Invariant tr) (hx : x.Invariant tr) : (powOf I R s x).Invariant tr := by
  refine exp_Invariant.2 ⟨(emNode_publishable hI hR).1, mkMult_Invariant fun a ha => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact hs
  · exact hx

theorem key_Invariant {c I R X Y : Bytes} {tr : ProofTrace} (hc : c.Invariant tr) (hI : isPub I = true)
    (hR : isPub R = true) (hX : X.Invariant tr) (hY : Y.Invariant tr) : (keyOf c I R X Y).Invariant tr := by
  unfold keyOf
  rw [node_Invariant_kdf kdf_role (by decide)]
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  refine tuple_Invariant sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hc, (isPub_publishable hI tr).1, (isPub_publishable hR tr).1, hX, hY⟩

/-- **A power that its session sent is publishable**: its exponent is a public power of its base
    (`sentLabel`). -/
theorem powOf_publishable {tr : ProofTrace} {I R s x : Bytes} (hI : isPub I = true) (hR : isPub R = true)
    (hs : s.Invariant tr) (hx : x.Invariant tr)
    (hsent : sentPow tr.erase x (emNode (node "hp" [I]) (node "hp" [R])) (mkMult [s, x])) :
    (powOf I R s x).Publishable tr := by
  refine ⟨powOf_Invariant hI hR hs hx, exp_label_pub.2 ⟨(emNode_publishable hI hR).2, ?_⟩⟩
  intro trL hle _
  refine ⟨mkMult [s, x], fun a ha => mem_dhAtoms_of_fw ha, .inr ?_, fun a _ hne => absurd rfl hne⟩
  show ((bpPowB mskPub (fun _ _ => Label.secret) _ _).join (sentLabel _ _)).IsCorrupt trL
  rw [Label.isCorrupt_join]
  exact .inr ⟨x, mkMult [s, x], sentPow_later hle hsent, .inl fun _ => rfl⟩

/-! ## Ephemeral exponents and master keys -/

theorem eph_label {T : ProofTrace} {j : Nat} {init : Bool} {I R s x : Bytes} (h : ephOk init I R s x (T.prefix j)) :
    x.label T = Label.secret := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.1.1)]; exact h.1.2.1

theorem eph_secret {T : ProofTrace} {j : Nat} {init : Bool} {I R s x : Bytes} {E : ExecTrace}
    (h : ephOk init I R s x (T.prefix j)) : ¬ (x.label T).IsCorrupt E := by
  rw [eph_label h]; exact Label.not_isCorrupt_secret _

theorem msk_rev {T : ProofTrace} {j : Nat} {s : Bytes} {E : ExecTrace} (h1 : mskOk s (T.prefix j))
    (h : (s.label T).IsCorrupt E) : ∃ i, ActionAt E i (LAction.user Action.MskRev) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h1.1.1), h1.1.2.1] at h; exact h

theorem eph_usage {T : ProofTrace} {j : Nat} {init : Bool} {I R s x : Bytes} (h : ephOk init I R s x (T.prefix j)) :
    x.usage T = ephUsage init I R s := by
  have hwf := Bytes.wellFormed_of_invariant _ _ h.1.1
  rcases h.1.2.2 with hu | hp
  · rw [← Bytes.usage.mono x _ T (Trace.prefix_le T j) hwf]; exact hu
  · exfalso
    rw [h.1.2.1] at hp
    exact Label.not_isCorrupt_secret _ (corrupt_of_canFlow hp)

/-- An ephemeral exponent is no master key (their usages differ). -/
theorem eph_ne_msk {T : ProofTrace} {j j' : Nat} {init : Bool} {I R s x m : Bytes}
    (hx : ephOk init I R s x (T.prefix j)) (hm : mskOk m (T.prefix j')) : x ≠ m := by
  rintro rfl
  have hu := eph_usage hx
  have hwf := Bytes.wellFormed_of_invariant _ _ hm.1.1
  rcases hm.1.2.2 with hu' | hp
  · rw [← Bytes.usage.mono x _ T (Trace.prefix_le T j') hwf, hu'] at hu
    cases init <;> simp [mskUsage, ephUsage] at hu
  · rw [label_trP hwf, eph_label hx] at hp
    exact Label.not_isCorrupt_secret _ (corrupt_of_canFlow hp)

/-- An ephemeral exponent's usage names its session. -/
theorem eph_same {T : ProofTrace} {j j' : Nat} {init init' : Bool} {I R s I' R' s' x : Bytes}
    (h1 : ephOk init I R s x (T.prefix j)) (h2 : ephOk init' I' R' s' x (T.prefix j')) :
    init = init' ∧ I = I' ∧ R = R' ∧ s = s' := by
  have := (eph_usage h1).symm.trans (eph_usage h2)
  simp only [ephUsage, Usage.mk.injEq, Option.some.injEq] at this
  obtain ⟨ht, -, hd⟩ := this
  have hd := (node_inj hd).2
  simp only [List.cons.injEq, and_true] at hd
  obtain ⟨rfl, rfl, rfl⟩ := hd
  refine ⟨?_, rfl, rfl, rfl⟩
  cases init <;> cases init' <;> simp_all

/-! ## The closure of the public scalars and powers -/

theorem mskPub_down : PDown mskPub := by
  intro p f f' tr ⟨⟨z, hz, h⟩, hc⟩ hd
  refine .inr ⟨⟨z, hz, fun a ha => ?_⟩, hc⟩
  have he : fw (dhFactors f') a = fw (dhFactors f) a := Classical.byContradiction fun hne => ha (hd a hne)
  rw [he] at ha ⊢
  exact h a ha

/-- **A power that a session sent** is on the session's base `em(hp(I), hp(R))`, with the exponent
    `s*x` of its master key and ephemeral exponent (the invariant of the stored `Init` or of the `Sid`). -/
theorem sentPow_inv {T : ProofTrace} (hinv : T.Invariant) {x b f0 : Bytes} (h : sentPow T.erase x b f0) :
    ∃ init I R s j, ephOk init I R s x (T.prefix j) ∧ b = emNode (node "hp" [I]) (node "hp" [R]) ∧
      f0 = mkMult [s, x] := by
  rcases h with ⟨A, B, i, hi⟩ | ⟨i, B, A, X, hi⟩
  · have h1 := stored_inv hinv hi
    simp only [stateInv_user] at h1
    obtain ⟨s, hx, he⟩ := h1
    have := (node_inj he).2
    simp only [List.cons.injEq, and_true] at this
    exact ⟨true, A, B, s, i, hx, this.1, this.2⟩
  · obtain ⟨ri, hri, hm⟩ := hi
    have hsid : sidOk x _ (T.prefix i) := Trace.eventInv_of_eventLoggedAt ri i T hinv hri _ hm
    obtain ⟨init, I, R, s, X', Y', he, hx, hown⟩ := hsid
    cases init
    · simp only [sidOf, Bool.false_eq_true, ↓reduceIte] at he hown
      obtain ⟨-, -, -, -, h5⟩ := tuple5_inj he
      rw [hown] at h5
      have := (node_inj h5).2
      simp only [List.cons.injEq, and_true] at this
      exact ⟨false, I, R, s, i, hx, this.1, this.2⟩
    · simp only [sidOf, ↓reduceIte] at he
      exact absurd (tuple5_inj he).1 (pub_ne (by decide))

/-- **The public powers are closed under dropping known atoms** (D69, D210): products of public scalars
    as `bpPowB`; from a sent `b^(s*x)`, dropping the master key `s` (corrupt once `MskRev()` is logged)
    leaves `b^x`, and `x` is secret. -/
theorem dh_drop (tr : ProofTrace) (hinv : tr.Invariant) : DHDropAt tr := by
  intro b f f' hf hd
  change ((bpPowB mskPub (fun _ _ => Label.secret) b f).join (sentLabel b f)).IsCorrupt tr.erase at hf
  change (∀ a, fw (dhFactors f') a = 0) ∨
    ((bpPowB mskPub (fun _ _ => Label.secret) b f').join (sentLabel b f')).IsCorrupt tr.erase
  rw [Label.isCorrupt_join] at hf
  rw [Label.isCorrupt_join]
  rcases hf with hf | ⟨x, f0, hsent, hown⟩
  · cases he : emArgs? b with
    | none => rw [bpPowB_of_none he] at hf; exact absurd hf (Label.not_isCorrupt_secret _)
    | some pq =>
      rw [bpPowB_of_some he] at hf ⊢
      exact .inr (.inl (prodPub_drop mskPub_down hf fun a ha => (hd a ha).1))
  · right; right
    refine ⟨x, f0, hsent, ?_⟩
    obtain ⟨init, I, R, s, j, hx, -, rfl⟩ := sentPow_inv hinv hsent
    have hxa := atom_of_fresh bytes_disjoint hx.2.1
    have hsa := atom_of_fresh bytes_disjoint hx.2.2.2
    by_cases hall : ∀ a, fw (dhFactors f') a = fw (dhFactors f) a
    · rcases hown with h1 | ⟨hm, h2, h3⟩
      · exact .inl fun a => (hall a).trans (h1 a)
      · exact .inr ⟨hm, (hall x).trans h2, fun a ha => by rw [hall a] at ha ⊢; exact h3 a ha⟩
    · obtain ⟨a0, ha0⟩ := Classical.not_forall.1 hall
      obtain ⟨h0, hc0⟩ := hd a0 ha0
      have hf0 : fw (dhFactors f) a0 ≠ 0 := fun h => ha0 (by rw [h0, h])
      have heq : fw (dhFactors f) a0 = fw (dhFactors (mkMult [s, x])) a0 := by
        rcases hown with h1 | ⟨-, -, h3⟩
        · exact h1 a0
        · exact Classical.byContradiction fun hne => hf0 (h3 a0 hne)
      have hx_eq : fw (dhFactors f) x = fw (dhFactors (mkMult [s, x])) x := by
        rcases hown with h1 | ⟨-, h2, -⟩
        · exact h1 x
        · exact h2
      rw [fw_two hsa hxa] at heq
      have hm : ∃ i, ActionAt tr.erase i (LAction.user Action.MskRev) := by
        by_cases has : s = a0
        · subst has; exact msk_rev hx.2.2 hc0
        · by_cases hax : x = a0
          · subst hax; exact absurd hc0 (eph_secret hx)
          · simp only [has, hax, ↓reduceIte] at heq; exact absurd heq (by simpa using hf0)
      have hfx' : fw (dhFactors f') x = fw (dhFactors f) x :=
        Classical.byContradiction fun hne => eph_secret hx (hd x hne).2
      refine .inr ⟨hm, hfx'.trans hx_eq, fun a ha => ?_⟩
      by_cases h' : fw (dhFactors f') a = fw (dhFactors f) a
      · rw [h'] at ha ⊢
        rcases hown with h1 | ⟨-, -, h3⟩
        · exact absurd (h1 a) ha
        · exact h3 a ha
      · exact (hd a h').1

instance : Tamarin.DHDrop := ⟨dh_drop⟩

/-- The public scalars of points and their pairings are closed (D153, D210). -/
instance : Tamarin.BPDrop := ⟨fun _ _ => .inr (by
  intro P hP
  have hpt : AppPreds.ptPub = some mskPub := rfl
  rw [hpt] at hP
  cases hP
  refine ⟨fun q f f' hf hd => mskPub_down q f f' _ hf (fun a ha => (hd a ha).1), fun p q f1 f2 h1 h2 => .inr ?_⟩
  show ((bpPowB mskPub (fun _ _ => Label.secret) _ _).join (sentLabel _ _)).IsCorrupt _
  rw [Label.isCorrupt_join, bpPowB_em]
  exact .inl ⟨f1, f2, h1, h2, fw_mult2 f1 f2⟩)⟩

#tamarin_proof_attacker_bp

/-! ## The rules keep the invariant -/

theorem setup_ok : RuleInvF KGC_Setup (fun _ _ => (fun _ => mskLabel, mskUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, KGC_Setup, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hok : mskOk fr[0] tr' := ⟨lift3 hle (hfr 0 (by decide)), (hfresh 0 (by decide)).1⟩
  refine ⟨?_, by simp [KGC_Setup]⟩
  intro c hc
  simp only [KGC_Setup, List.mem_singleton] at hc
  subst hc
  exact hok⟩

theorem request_ok (hbd : BytesDisjoint) :
    RuleInvP KGC_request (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h1 := hprems (Prem.persistent (LFact.user (Fact.MSK σ.msk))) (by simp [KGC_request])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hh, hmem⟩ := mem_zip_of_length hlen (Prem.persistent (LFact.user (Fact.MSK σ.msk))) (by simp [KGC_request])
  have hst0 : Stored tr.erase (Fact.MSK σ.msk) := ⟨hh, hst _ hmem⟩
  refine ⟨by simp [eventInv_mkInstance, KGC_request], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [KGC_request]⟩
  intro c hc
  simp only [KGC_request, List.mem_singleton] at hc
  subst hc
  exact ⟨σ.msk, pmult_hp hbd h1.2, mskOk_later hle h1, hst0.later (Trace.erase.mono _ _ hle)⟩⟩

theorem reveal_ltk_ok (hbd : BytesDisjoint) :
    RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.LTK σ.ID σ.skID))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨s, hsk, hs, hsS⟩ := hp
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
  have hsa := atom_of_fresh hbd hs.2
  refine ⟨pmult_Invariant.2 ⟨hs'.1.1, hhp.1⟩, ?_⟩
  unfold ltkOf
  rw [pmult_label, pmultLabel_some rfl, Label.meet_canFlow]
  refine ⟨hhp.2, fun trL hleL _ => ⟨s, fun a ha => mem_dhAtoms_of_fw ha, .inr ?_, fun a _ hne => absurd rfl hne⟩⟩
  refine ⟨⟨s, hsS.later (Trace.le_trans _ _ _ (Trace.erase.mono _ _ hle) hleL), fun a ha => ?_⟩,
    σ.ID, rfl, i, actionAt_later hleL hi⟩
  rw [fw_atomic hsa] at ha ⊢
  by_cases h : s = a
  · subst h; simp
  · simp [h] at ha⟩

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

theorem reveal_sessk_ok : RuleInv Reveal_session_key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sessk σ.ey σ.sek))) (by simp [Reveal_session_key])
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

/-- **`Init_1`**: its ephemeral exponent is secret, with the usage of its session; its `X` is public once
    its state fact `Init` is stored (`RuleInvS`, D218), which names `B`. -/
theorem init1_ok (hbd : BytesDisjoint) :
    RuleInvS Init_1 (fun σ _ => (fun _ => Label.secret, fun _ => ephUsage true σ.A σ.B σ.s)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems _
  obtain ⟨hA, hsf, hB⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.LTK σ.A (Init_1.skA σ fr)))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨s, hsk, hs, -⟩ := h1
  have hsk' : Init_1.skA σ fr = ltkOf σ.s σ.A := pmult_hp hbd hsf
  obtain rfl := ltkOf_inj (hsk'.symm.trans hsk)
  have hf0 := (hfresh 0 (by decide)).1
  have hok : ephOk true σ.A σ.B σ.s fr[0] tr := ⟨hfr 0 (by decide), hf0, hs⟩
  have hX : Init_1.X σ fr = powOf σ.A σ.B σ.s fr[0] := by
    show em(Init_1.skA σ fr, hp(σ.B)) ^ₜ fr[0] = _
    rw [hsk', exp_eq, em_eq, eh, em_init hbd hsf]
    exact pow_eq hbd hsf hf0
  refine ⟨by simp [eventInv_mkInstance, Init_1], ?_⟩
  intro tr' hle _ _
  have hok' := ephOk_later hle hok
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_singleton] at hc
    subst hc
    exact ⟨σ.s, hok', hX⟩
  · intro tr'' hle' _ hstored m hm
    simp only [Init_1, List.mem_singleton] at hm
    subst hm
    have hst : Stored tr''.erase (Fact.Init fr[0] σ.A σ.B (Init_1.X σ fr)) := hstored _ (List.mem_singleton.2 rfl)
    rw [hX] at hst ⊢
    have hok'' := ephOk_later hle' hok'
    exact powOf_publishable hA hB hok''.2.2.1.1 hok''.1.1 (.inl ⟨σ.A, σ.B, hst⟩)⟩

theorem init2_ok : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hA, hB, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init σ.ex σ.A σ.B σ.X))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨s, hok, hX⟩ := h1
  have h4 := hprems (Prem.linear (LFact.In σ.Y)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h4
  have hkey : Init_2.sessKey σ fr = keyOf (mkExp σ.Y σ.ex) σ.A σ.B σ.X σ.Y := by
    show kdf(⟪σ.Y ^ₜ σ.ex, σ.A, σ.B, σ.X, σ.Y⟫) = _
    rw [ek, exp_eq]
    rfl
  have hXi : σ.X.Invariant tr := by rw [hX]; exact powOf_Invariant hA hB hok.2.2.1.1 hok.1.1
  have hki : (Init_2.sessKey σ fr).Invariant tr := by
    rw [hkey]
    exact key_Invariant (mkExp_Invariant h4.1 hok.1.1) hA hB hXi h4.1
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · refine ⟨hki, true, σ.A, σ.B, s, σ.X, σ.Y, hok, ⟨rfl, rfl, hX, h4, hkey⟩, ?_, ?_, ?_, ?_⟩
      · simp [Init_2, sidOf]
      · simp [Init_2, sidOf]
      · simp [Init_2]
      · intro s' hs'
        simp [Init_2] at hs'
        rw [hs']; rfl
    · exact ⟨true, σ.A, σ.B, s, σ.X, σ.Y, rfl, hok, hX⟩
    · trivial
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
    RuleInvF Resp_1 (fun σ _ => (fun _ => Label.secret, ephUsage false σ.A σ.B σ.s)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  obtain ⟨hB, hsf, -, hA⟩ := hwf
  have h2 := hprems (Prem.persistent (LFact.user (Fact.LTK σ.B (Resp_1.skB σ fr)))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨s, hsk, hs, -⟩ := h2
  have hsk' : Resp_1.skB σ fr = ltkOf σ.s σ.B := pmult_hp hbd hsf
  obtain rfl := ltkOf_inj (hsk'.symm.trans hsk)
  have h3 := hprems (Prem.linear (LFact.In σ.X)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h3
  have hf0 := (hfresh 0 (by decide)).1
  have hok : ephOk false σ.A σ.B σ.s fr[0] tr := ⟨hfr 0 (by decide), hf0, hs⟩
  have hY : Resp_1.Y σ fr = powOf σ.A σ.B σ.s fr[0] := by
    show em(hp(σ.A), Resp_1.skB σ fr) ^ₜ fr[0] = _
    rw [hsk', exp_eq, em_eq, eh, em_resp hbd hsf]
    exact pow_eq hbd hsf hf0
  have hkey : Resp_1.sessKey σ fr = keyOf (mkExp σ.X fr[0]) σ.A σ.B σ.X (powOf σ.A σ.B σ.s fr[0]) := by
    show kdf(⟪σ.X ^ₜ fr[0], σ.A, σ.B, σ.X, Resp_1.Y σ fr⟫) = _
    rw [hY, ek, exp_eq]
    rfl
  have hki : (Resp_1.sessKey σ fr).Invariant tr := by
    rw [hkey]
    exact key_Invariant (mkExp_Invariant h3.1 hok.1.1) hA hB h3.1 (powOf_Invariant hA hB hs.1.1 hok.1.1)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · refine ⟨hki, false, σ.A, σ.B, σ.s, σ.X, powOf σ.A σ.B σ.s fr[0], hok, ⟨rfl, rfl, rfl, h3, hkey⟩, ?_, ?_, ?_, ?_⟩
      · simp [Resp_1, sidOf, hY]
      · simp [Resp_1, sidOf, hY]
      · simp [Resp_1]
      · intro s' hs'
        simp [Resp_1] at hs'
        rw [hs', hY]; rfl
    · exact ⟨false, σ.A, σ.B, σ.s, σ.X, powOf σ.A σ.B σ.s fr[0], by rw [hY]; rfl, hok, rfl⟩
    · trivial
    · trivial
  · intro tr' hle _ hlog
    have hok' := ephOk_later hle hok
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [Resp_1, List.mem_singleton] at hc
      subst hc
      have hi := actionAt_of_loggedAt hlog (a := Action.Accept fr[0] σ.B σ.A (Resp_1.sessKey σ fr))
        (by simp [Resp_1]; rfl)
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hki, ⟨_, hkey⟩, _, _, _, hi⟩
    · intro m hm
      simp only [Resp_1, List.mem_singleton] at hm
      subst hm
      have hi := actionAt_of_loggedAt hlog
        (a := Action.Sid fr[0] ⟪pub "Resp", σ.B, σ.A, σ.X, Resp_1.Y σ fr⟫) (by simp [Resp_1]; rfl)
      rw [hY] at hi ⊢
      exact powOf_publishable hA hB hok'.2.2.1.1 hok'.1.1 (.inr ⟨_, σ.B, σ.A, σ.X, hi⟩)⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvS r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, setup_ok.toS⟩
  · exact ⟨_, (request_ok hbd).toS⟩
  · exact ⟨_, (reveal_ltk_ok hbd).toS⟩
  · exact ⟨_, reveal_msk_ok.toS⟩
  · exact ⟨_, reveal_sessk_ok.toS⟩
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, init2_ok.toS⟩
  · exact ⟨_, (resp1_ok hbd).toS⟩

/-! ## The lemma -/

theorem ite_one (t : Bytes) : (if t = t then (1 : Int) else 0) = 1 := by simp

theorem fw_one (a : Bytes) : fw (dhFactors (node "one" [])) a = 0 := by rw [dhFactors_one]; rfl

theorem neutral_eq : DH_neutral() = node "DH_neutral" [] := by
  unfold app; simp [show sig.dh = true from rfl, Semantics.Signature.dhSyms, dhApp]

theorem sidOf_inj {b b' : Bool} {I R X Y I' R' X' Y' : Bytes} (h : sidOf b I R X Y = sidOf b' I' R' X' Y') :
    b = b' ∧ I = I' ∧ R = R' ∧ X = X' ∧ Y = Y' := by
  cases b <;> cases b' <;> simp only [sidOf, Bool.false_eq_true, ↓reduceIte] at h <;>
    obtain ⟨h1, h2, h3, h4, h5⟩ := tuple5_inj h
  · exact ⟨rfl, h3, h2, h4, h5⟩
  · exact absurd h1 (pub_ne (by decide))
  · exact absurd h1 (pub_ne (by decide))
  · exact ⟨rfl, h2, h3, h4, h5⟩

/-- The exponents of `e` and of a witness `f` of its part agree at an atom that is not corrupt. -/
theorem agree {g : Bytes → Label} {E : ExecTrace} {e f : Bytes}
    (hfs : ∀ a, fw (dhFactors f) a ≠ 0 → a ∈ dhAtoms e)
    (hfr : ∀ a ∈ dhAtoms e, fw (dhFactors e) a ≠ fw (dhFactors f) a → (g a).IsCorrupt E)
    {a : Bytes} (ha : ¬ (g a).IsCorrupt E) : fw (dhFactors e) a = fw (dhFactors f) a := by
  by_cases hm : a ∈ dhAtoms e
  · exact Classical.byContradiction fun hne => ha (hfr a hm hne)
  · have h1 : fw (dhFactors e) a = 0 := Classical.byContradiction fun hne => hm (mem_dhAtoms_of_fw hne)
    have h2 : fw (dhFactors f) a = 0 := Classical.byContradiction fun hne => hm (hfs a hne)
    rw [h1, h2]

/-- **What a public power of a base is** (on a trace with the invariant): a product of public scalars
    of its base points (master keys, with a revealed long-term key unless there are none), or what a
    session sent. -/
theorem pubPow_cases {T : ProofTrace} (hinv : T.Invariant) {b f : Bytes}
    (h : (AppPreds.dhPubB b f).IsCorrupt T.erase) :
    (∃ p q, emArgs? b = some (p, q) ∧ (∀ a, fw (dhFactors f) a ≠ 0 → ∃ j, mskOk a (T.prefix j)) ∧
       ((∀ a, fw (dhFactors f) a = 0) ∨ (ltkPt p).IsCorrupt T.erase ∨ (ltkPt q).IsCorrupt T.erase)) ∨
    (∃ x init I R s j, ephOk init I R s x (T.prefix j) ∧ b = emNode (node "hp" [I]) (node "hp" [R]) ∧
       ownExp T.erase x (mkMult [s, x]) f) := by
  change ((bpPowB mskPub (fun _ _ => Label.secret) b f).join (sentLabel b f)).IsCorrupt T.erase at h
  rw [Label.isCorrupt_join] at h
  rcases h with h | ⟨x, f0, hsent, hown⟩
  · cases he : emArgs? b with
    | none => rw [bpPowB_of_none he] at h; exact absurd h (Label.not_isCorrupt_secret _)
    | some pq =>
      obtain ⟨p, q⟩ := pq
      rw [bpPowB_of_some he] at h
      obtain ⟨f1, f2, h1, h2, hs⟩ := h
      left
      have hm : ∀ r f', ((∀ a, fw (dhFactors f') a = 0) ∨ (mskPub r f').IsCorrupt T.erase) →
          ∀ a, fw (dhFactors f') a ≠ 0 → ∃ j, mskOk a (T.prefix j) := by
        rintro r f' (hz | ⟨⟨z, ⟨i, hi⟩, hz⟩, -⟩) a ha
        · exact absurd (hz a) ha
        · obtain ⟨rfl, -⟩ := hz a ha
          have := stored_inv hinv hi
          simp only [stateInv_user] at this
          exact ⟨i, this⟩
      refine ⟨p, q, rfl, fun a ha => ?_, ?_⟩
      · rw [hs] at ha
        by_cases h1a : fw (dhFactors f1) a = 0
        · exact hm q f2 h2 a (by omega)
        · exact hm p f1 h1 a h1a
      · rcases h1 with hz1 | ⟨-, hc1⟩
        · rcases h2 with hz2 | ⟨-, hc2⟩
          · exact .inl fun a => by rw [hs, hz1, hz2]; rfl
          · exact .inr (.inr hc2)
        · exact .inr (.inl hc1)
  · obtain ⟨init, I, R, s, j, hx, hb, rfl⟩ := sentPow_inv hinv hsent
    exact .inr ⟨x, init, I, R, s, j, hx, hb, hown⟩

theorem ownExp_atoms {E : ExecTrace} {x s f : Bytes} (hs : dhFactors s = [(s, 1)]) (hx : dhFactors x = [(x, 1)])
    (h : ownExp E x (mkMult [s, x]) f) {a : Bytes} (ha : fw (dhFactors f) a ≠ 0) : a = s ∨ a = x := by
  have he : fw (dhFactors f) a = fw (dhFactors (mkMult [s, x])) a := by
    rcases h with h1 | ⟨-, -, h3⟩
    · exact h1 a
    · exact Classical.byContradiction fun hne => ha (h3 a hne)
  rw [he, fw_two hs hx] at ha
  by_cases h1 : s = a
  · exact .inl h1.symm
  · by_cases h2 : x = a
    · exact .inr h2.symm
    · simp [h1, h2] at ha

theorem ownExp_own {E : ExecTrace} {x s f : Bytes} (hs : dhFactors s = [(s, 1)]) (hx : dhFactors x = [(x, 1)])
    (hsx : s ≠ x) (h : ownExp E x (mkMult [s, x]) f) : fw (dhFactors f) x = 1 := by
  have : fw (dhFactors f) x = fw (dhFactors (mkMult [s, x])) x := by
    rcases h with h1 | ⟨-, h2, -⟩
    · exact h1 x
    · exact h2
  rw [this, fw_two hs hx]; simp [hsx]

/-- **A public power with an ephemeral exponent `x`** is a power that `x`'s session sent: on its base
    `em(hp(I), hp(R))`, with `x` once, and otherwise its master key (or nothing, once `MskRev()`). -/
theorem eph_in_pub {T : ProofTrace} (hinv : T.Invariant) {b f : Bytes} {init : Bool} {I R s x : Bytes} {j : Nat}
    (hx : ephOk init I R s x (T.prefix j)) (h : (AppPreds.dhPubB b f).IsCorrupt T.erase)
    (hfx : fw (dhFactors f) x ≠ 0) :
    b = emNode (node "hp" [I]) (node "hp" [R]) ∧ ownExp T.erase x (mkMult [s, x]) f ∧ fw (dhFactors f) x = 1 := by
  rcases pubPow_cases hinv h with ⟨p, q, -, hm, -⟩ | ⟨x', init', I', R', s', j', hx', hb, hown⟩
  · obtain ⟨j', hm'⟩ := hm x hfx
    exact absurd rfl (eph_ne_msk hx hm')
  · have hsa := atom_of_fresh bytes_disjoint hx'.2.2.2
    have hxa := atom_of_fresh bytes_disjoint hx'.2.1
    rcases ownExp_atoms hsa hxa hown hfx with h1 | h1
    · exact absurd h1 (eph_ne_msk hx hx'.2.2)
    · subst h1
      obtain ⟨-, rfl, rfl, rfl⟩ := eph_same hx hx'
      exact ⟨hb, hown, ownExp_own hsa hxa (Ne.symm (eph_ne_msk hx hx'.2.2)) hown⟩

/-- **The first component `V^t` of a session's key, for a publishable `V` other than `DH_neutral`, is
    corrupt only if `MskRev()` or the long-term key of `I` or `R` was revealed**: the public power of
    `V^t` is the session's own exponent `s*t` on the base `em(hp(I), hp(R))`, so `V` is
    `em(hp(I), hp(R))^(s*…)`, which needs `s` or a public scalar of `hp(I)` or `hp(R)`. -/
theorem own_corrupt {T : ProofTrace} (hinv : T.Invariant) {init : Bool} {I R s t V : Bytes} {j j' : Nat}
    (ht : ephOk init I R s t (T.prefix j)) (hV : V.Publishable (T.prefix j')) (hVn : ¬ V = DH_neutral())
    (h : ((mkExp V t).label T).IsCorrupt T.erase) :
    (∃ i, ActionAt T.erase i (LAction.user Action.MskRev)) ∨
      (∃ i, ActionAt T.erase i (LAction.user (Action.LtkRev I))) ∨
      ∃ i, ActionAt T.erase i (LAction.user (Action.LtkRev R)) := by
  have hbd : BytesDisjoint := bytes_disjoint
  have hta := atom_of_fresh hbd ht.2.1
  have hsa := atom_of_fresh hbd ht.2.2.2
  have hst : s ≠ t := Ne.symm (eph_ne_msk ht ht.2.2)
  have hnt : ¬ (t.label T).IsCorrupt T.erase := eph_secret ht
  -- `V`'s label is corrupt
  have hVc : (V.label T).IsCorrupt T.erase :=
    corrupt_of_canFlow (Bytes.Publishable.mono_fast V _ T (Trace.prefix_le T j') hV).2
  -- the public scalars of `hp(I)` and `hp(R)`
  have hltk : ∀ p, (ltkPt p).IsCorrupt T.erase → (p = node "hp" [I] ∨ p = node "hp" [R]) →
      (∃ i, ActionAt T.erase i (LAction.user (Action.LtkRev I))) ∨
        ∃ i, ActionAt T.erase i (LAction.user (Action.LtkRev R)) := by
    rintro p ⟨X, hX, i, hi⟩ (rfl | rfl)
    · have := (node_inj hX).2; simp only [List.cons.injEq, and_true] at this; subst this; exact .inl ⟨i, hi⟩
    · have := (node_inj hX).2; simp only [List.cons.injEq, and_true] at this; subst this; exact .inr ⟨i, hi⟩
  have hemArgs : ∀ p q, emArgs? (emNode (node "hp" [I]) (node "hp" [R])) = some (p, q) →
      (p = node "hp" [I] ∨ p = node "hp" [R]) ∧ (q = node "hp" [I] ∨ q = node "hp" [R]) := by
    intro p q he
    unfold emNode at he
    split at he <;> rw [emArgs?_node] at he <;> simp only [Option.some.injEq, Prod.mk.injEq] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;> simp
  -- no publishable power has `t` with exponent `-1`
  have hneg : ∀ b e0, ((node "exp" [b, e0]).label T).IsCorrupt T.erase → fw (dhFactors e0) t = -1 → False := by
    intro b e0 hc hm1
    obtain ⟨f, hfs, hfp, hfr⟩ := (exp_corrupt_iff.1 hc).2
    have hag := agree hfs hfr hnt
    rw [hm1] at hag
    rcases hfp with hz | hp
    · rw [hz t] at hag; omega
    · have := (eph_in_pub hinv ht hp (by omega)).2.2
      omega
  by_cases hVe : ∃ b e0, V = node "exp" [b, e0]
  · obtain ⟨b, e0, rfl⟩ := hVe
    have hM : ∀ a, fw (dhFactors (mkMult [e0, t])) a = fw (dhFactors e0) a + (if t = a then 1 else 0) :=
      fun a => by rw [fw_mult2, fw_atomic hta]
    by_cases hm : mkMult [e0, t] = node "one" []
    · -- `t` cancels: `e0` has `t` with exponent `-1`
      exfalso
      refine hneg b e0 hVc ?_
      have := congrArg (fun z => fw (dhFactors z) t) hm
      rw [hM, fw_one, ite_one] at this
      omega
    rw [mkExp_exp (one_of_fresh hbd ht.2.1) hm] at h
    obtain ⟨f, hfs, hfp, hfr⟩ := (exp_corrupt_iff.1 h).2
    have hagt := agree hfs hfr hnt
    have hz : fw (dhFactors e0) t ≠ -1 := fun hz => hneg b e0 hVc hz
    have hft : fw (dhFactors f) t ≠ 0 := by rw [← hagt, hM, ite_one]; omega
    rcases hfp with hz' | hp
    · exact absurd (hz' t) hft
    obtain ⟨hb, hown, -⟩ := eph_in_pub hinv ht hp hft
    subst hb
    by_cases hmsk : ∃ i, ActionAt T.erase i (LAction.user Action.MskRev)
    · exact .inl hmsk
    have hns : ¬ (s.label T).IsCorrupt T.erase := fun hc => hmsk (msk_rev ht.2.2 hc)
    have hfeq : ∀ a, fw (dhFactors f) a = fw (dhFactors (mkMult [s, t])) a :=
      hown.resolve_right fun ⟨hm', _⟩ => hmsk hm'
    -- `e0` has `s` once
    have hs1 : fw (dhFactors e0) s = 1 := by
      have := agree hfs hfr hns
      rw [hM, hfeq, fw_two hsa hta] at this
      simp [Ne.symm hst] at this
      omega
    -- the public power of `V = b^e0`
    obtain ⟨f'', hfs'', hfp'', hfr''⟩ := (exp_corrupt_iff.1 hVc).2
    have hfs1 : fw (dhFactors f'') s = 1 := by rw [← agree hfs'' hfr'' hns, hs1]
    rcases hfp'' with hz'' | hp''
    · rw [hz'' s] at hfs1; omega
    rcases pubPow_cases hinv hp'' with ⟨p, q, he, -, hpq⟩ | ⟨x'', init'', I'', R'', s'', j'', hx'', -, hown''⟩
    · obtain ⟨hp', hq'⟩ := hemArgs p q he
      rcases hpq with hz | hc | hc
      · rw [hz s] at hfs1; omega
      · exact .inr (hltk p hc hp')
      · exact .inr (hltk q hc hq')
    · -- a sent power with an ephemeral `x''`: `x''` is in `e0`, hence in `e0*t`, but not in `s*t`
      exfalso
      have hsa'' := atom_of_fresh hbd hx''.2.2.2
      have hxa'' := atom_of_fresh hbd hx''.2.1
      have h1 := ownExp_own hsa'' hxa'' (Ne.symm (eph_ne_msk hx'' hx''.2.2)) hown''
      have hnx : ¬ (x''.label T).IsCorrupt T.erase := eph_secret hx''
      have h2 := agree hfs'' hfr'' hnx
      have h3 := agree hfs hfr hnx
      have hsx : s ≠ x'' := Ne.symm (eph_ne_msk hx'' ht.2.2)
      rw [hM, hfeq, fw_two hsa hta, h2, h1] at h3
      simp only [hsx, ↓reduceIte] at h3
      rcases Classical.em (t = x'') with htx | htx <;> simp [htx] at h3
  · -- `V` is no power: `V^t = exp(V, t)`
    have hexp : mkExp V t = node "exp" [V, t] := by
      unfold mkExp
      simp only [one_of_fresh hbd ht.2.1, ↓reduceIte]
      split
      · rename_i v hv
        split
        · rename_i hsym hargs
          exfalso; apply hVn
          have hx := eq_node_of_view' hv
          rw [hsym, hargs] at hx
          rw [hx, neutral_eq]
        · rename_i b e0 hsym hargs
          exfalso; apply hVe
          have hx := eq_node_of_view' hv
          rw [hsym, hargs] at hx
          exact ⟨b, e0, hx⟩
        · rfl
      · rfl
    rw [hexp] at h
    obtain ⟨f, hfs, hfp, hfr⟩ := (exp_corrupt_iff.1 h).2
    have hagt := agree hfs hfr hnt
    have hft : fw (dhFactors f) t = 1 := by rw [← hagt, fw_atomic hta]; simp
    rcases hfp with hz | hp
    · rw [hz t] at hft; omega
    obtain ⟨-, hown, -⟩ := eph_in_pub hinv ht hp (by omega)
    rcases hown with hfeq | ⟨hm', -⟩
    · -- `f` has `s`, which is no atom of `t`
      exfalso
      have hfs0 : fw (dhFactors f) s ≠ 0 := by rw [hfeq, fw_two hsa hta, ite_one]; split <;> omega
      have hm := hfs s hfs0
      rw [dhAtoms_of_none (view_of_fresh hbd ht.2.1)] at hm
      simp only [List.mem_singleton] at hm
      exact hst hm
    · exact .inl hm'

/-- **With a matching session, the first component is secret**: `V = em(hp(I), hp(R))^(s'*m)` is the
    peer's power, and `V^t` has the two ephemeral exponents `m` and `t`, which no public power has. -/
theorem match_secret {T : ProofTrace} (hinv : T.Invariant) {init : Bool} {I R s s' t m : Bytes} {j j' : Nat}
    (ht : ephOk init I R s t (T.prefix j)) (hm : ephOk (!init) I R s' m (T.prefix j'))
    (h : ((mkExp (powOf I R s' m) t).label T).IsCorrupt T.erase) : False := by
  have hbd : BytesDisjoint := bytes_disjoint
  have hta := atom_of_fresh hbd ht.2.1
  have hma := atom_of_fresh hbd hm.2.1
  have hsa' := atom_of_fresh hbd hm.2.2.2
  have hmt : m ≠ t := fun he => by
    subst he
    have := (eph_same ht hm).1
    cases init <;> simp at this
  have hs't : s' ≠ t := Ne.symm (eph_ne_msk ht hm.2.2)
  have hs'm : s' ≠ m := Ne.symm (eph_ne_msk hm hm.2.2)
  have hM : ∀ a, fw (dhFactors (mkMult [mkMult [s', m], t])) a =
      (if s' = a then 1 else 0) + (if m = a then 1 else 0) + (if t = a then 1 else 0) := fun a => by
    rw [fw_mult2, fw_two hsa' hma, fw_atomic hta]
  have hne : mkMult [mkMult [s', m], t] ≠ node "one" [] := fun he => by
    have := congrArg (fun z => fw (dhFactors z) t) he
    rw [hM, fw_one, ite_one] at this
    simp only [hs't, hmt, ↓reduceIte] at this
    omega
  unfold powOf at h
  rw [mkExp_exp (one_of_fresh hbd ht.2.1) hne] at h
  obtain ⟨f, hfs, hfp, hfr⟩ := (exp_corrupt_iff.1 h).2
  have hft := agree hfs hfr (eph_secret ht (E := T.erase))
  have hfm := agree hfs hfr (eph_secret hm (E := T.erase))
  rw [hM] at hft hfm
  simp only [hs't, hmt, hs'm, Ne.symm hmt, ↓reduceIte] at hft hfm
  rcases hfp with hz | hp
  · rw [hz t] at hft; simp at hft
  · obtain ⟨-, hown, -⟩ := eph_in_pub hinv ht hp (by omega)
    have hsa := atom_of_fresh hbd ht.2.2.2
    rcases ownExp_atoms hsa hta hown (a := m) (by omega) with h1 | h1
    · exact eph_ne_msk hm ht.2.2 h1
    · exact hmt h1

/-- Two sessions that sent the same power are one. -/
theorem pow_same {T : ProofTrace} {init init' : Bool} {I R s t I' R' s' t' : Bytes} {j j' : Nat}
    (ht : ephOk init I R s t (T.prefix j)) (ht' : ephOk init' I' R' s' t' (T.prefix j'))
    (h : powOf I R s t = powOf I' R' s' t') : t = t' := by
  have hbd : BytesDisjoint := bytes_disjoint
  have he := (node_inj h).2
  simp only [List.cons.injEq, and_true] at he
  have := congrArg (fun z => fw (dhFactors z) t') he.2
  simp only [fw_two (atom_of_fresh hbd ht.2.2.2) (atom_of_fresh hbd ht.2.1),
    fw_two (atom_of_fresh hbd ht'.2.2.2) (atom_of_fresh hbd ht'.2.1)] at this
  have h1 : s' ≠ t' := Ne.symm (eph_ne_msk ht' ht'.2.2)
  have h2 : s ≠ t' := Ne.symm (eph_ne_msk ht' ht.2.2)
  simp only [h1, h2, ↓reduceIte] at this
  by_cases htt : t = t'
  · exact htt
  · simp [htt] at this

/-- **`key_secrecy`**, proven with Bob DyLean's methodology: a known session key
    `kdf(<V^test, I, R, X, Y>)` was revealed by a session with the same `kdf` argument (the test itself,
    or a session whose `Sid` is the test's `Match`), or its first component `V^test` is corrupt: with a
    matching session `V` is the peer's power and `V^test` is secret (`match_secret`); without one,
    `V^test` gives `MskRev()`, `LtkRev(I)` or `LtkRev(R)` (`own_corrupt`). `V` is not `DH_neutral`
    (restriction `notneutral`). -/
theorem key_secrecy_proof : key_secrecy := by
  have hbd : BytesDisjoint := bytes_disjoint
  have hdj : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin hres i1 i2 test A B k ⟨hi, hK⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantS rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hacc : accOk test A B k ri.actions (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, init, I, R, s, X, Y, hex, hcase, -, hmatchm, hnn, hmuniq⟩ := hacc
  have hM : ActionAt trP.erase i1 (LAction.user (Action.Match test (sidOf (!init) I R X Y))) := ⟨ri, hri, hmatchm⟩
  -- the test's view: its own power, and the peer's value `V`, publishable and not `DH_neutral`
  have hview : ∃ V, (if init then X else Y) = powOf I R s test ∧ (if init then Y else X) = V ∧
      V.Publishable (trP.prefix i1) ∧ k = keyOf (mkExp V test) I R X Y ∧
      ((A = I ∧ B = R) ∨ (A = R ∧ B = I)) := by
    cases init
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcase ⊢
      obtain ⟨hA, hB, hY, hXp, hk⟩ := hcase
      exact ⟨X, hY, rfl, hXp, hk, .inr ⟨hA, hB⟩⟩
    · simp only [↓reduceIte] at hcase ⊢
      obtain ⟨hA, hB, hX, hYp, hk⟩ := hcase
      exact ⟨Y, hX, rfl, hYp, hk, .inl ⟨hA, hB⟩⟩
  obtain ⟨V, hown, hV, hVp, hk, hAB⟩ := hview
  have hVn : ¬ V = DH_neutral() := hres.1 V i1 ⟨ri, hri, by rw [← hV]; exact hnn⟩
  -- a matching session's power is the peer's value
  have hms : ∀ m i3 i4 sd, ActionAt trP.erase i3 (LAction.user (Action.Sid m sd)) →
      ActionAt trP.erase i4 (LAction.user (Action.Match test sd)) →
      ∃ s', ephOk (!init) I R s' m (trP.prefix i3) ∧ V = powOf I R s' m := by
    intro m i3 i4 sd h3 h4
    obtain rfl := match_same_event hdj h hlin h4 hM
    obtain ⟨r4, hr4, hm4⟩ := h4
    obtain rfl := eventLoggedAt_unique hr4 hri
    obtain rfl := hmuniq _ hm4
    obtain ⟨r3, hr3, hm3⟩ := h3
    have hsid : sidOk m _ (trP.prefix i3) := Trace.eventInv_of_eventLoggedAt r3 i3 trP hinv hr3 _ hm3
    obtain ⟨init3, I3, R3, s3, X3, Y3, he, hmOk, hown3⟩ := hsid
    obtain ⟨hb, h1, h2, h3, h4⟩ := sidOf_inj he
    subst h1 h2 h3 h4 hb
    refine ⟨s3, hmOk, ?_⟩
    cases init <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hown3 hV <;>
      rw [← hV, hown3]
  -- the key is known, so its label is corrupt
  obtain ⟨hki, hkc⟩ := known_corrupt hinv hK
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), hk] at hkc
  unfold keyOf at hkc
  rcases kdf_corrupt kdf_role (by decide) hkc with ⟨tid, n, hn, j', A', B', hj'⟩ | hargs
  · -- a session `tid` that accepted the key revealed it: the test, or a matching session
    obtain ⟨ri', hri', hm'⟩ := hj'
    have hacc' : accOk tid A' B' _ ri'.actions (trP.prefix j') :=
      Trace.eventInv_of_eventLoggedAt ri' j' trP hinv hri' _ hm'
    obtain ⟨-, init', I', R', s', X', Y', htid, hcase', hsid', -, -, -⟩ := hacc'
    have hSid : ActionAt trP.erase j' (LAction.user (Action.Sid tid (sidOf init' I' R' X' Y'))) := ⟨ri', hri', hsid'⟩
    have hboth : (if init' then X' else Y') = powOf I' R' s' tid ∧
        ∃ c', node "kdf" [⟪mkExp V test, I, R, X, Y⟫] = keyOf c' I' R' X' Y' := by
      revert hcase'
      cases init' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro hc <;>
        exact ⟨hc.2.2.1, _, hc.2.2.2.2⟩
    obtain ⟨hown', c', hk'⟩ := hboth
    have ha := (node_inj hk').2
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := tuple5_inj ha
    by_cases hii : init' = init
    · -- the same role: the same power, so `tid` is the test
      subst hii
      left
      have := pow_same hex htid (hown.symm.trans hown')
      subst this
      exact ⟨n, hn⟩
    · -- the other role: `tid`'s `Sid` is the test's `Match`
      have hii' : init' = !init := by cases init <;> cases init' <;> simp_all
      subst hii'
      right; right; left
      exact ⟨tid, j', i1, _, ⟨hSid, hM⟩, ⟨n, hn⟩⟩
  · -- all components of the argument are corrupt, the first `V^test` too
    have hm := hargs _ (List.mem_singleton.2 rfl)
    have hc := tuple_corrupt sig_known rfl hm (mkExp V test) (by simp)
    by_cases hmatch : ∃ matching i3 i4 sid, ActionAt trP.erase i3 (LAction.user (Action.Sid matching sid)) ∧
        ActionAt trP.erase i4 (LAction.user (Action.Match test sid))
    · exfalso
      obtain ⟨m, i3, i4, sd, h3, h4⟩ := hmatch
      obtain ⟨s', hmOk, hVm⟩ := hms m i3 i4 sd h3 h4
      rw [hVm] at hc
      exact match_secret hinv hex hmOk hc
    · right; right; right
      refine ⟨hmatch, ?_⟩
      rcases own_corrupt hinv hex hVp hVn hc with h' | h' | h'
      · exact .inr (.inr h')
      · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl h')
        · exact .inl h'
      · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl h'
        · exact .inr (.inl h')

end Scott

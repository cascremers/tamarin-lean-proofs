/-
  Design document §14 item 38 (D204, D205): `CK_secure_UM3` of
  `examples/csf26-ac/multiset-UD/dh/UM_three_pass.spthy` (and its identical copy in `fast/`), the copy whose
  multiset union is the user-defined AC symbol `add`, with Bob DyLean's labels: the proof of
  `Distribution/examples/ake/dh/UM_three_pass/Proofs.lean` ported (`scripts/port_ac_multiset.py`; `KnownEqsAC` and the `_ac`
  proof setup). The printed rules have no `let`s: the original's `I_Complete.sid`, `R_Activate.conf`, …
  are defined here, written out (`@[simp]`); the statement's disjunctions nest to the left, which the
  final step converts from the original's (`Concl`). The original's description follows.
-/
/-
  Design document §16 (D95): the lemma `CK_secure_UM3` of `examples/ake/dh/UM_three_pass.spthy` (the
  three-pass Unified Model with key confirmation), proven with Bob DyLean's methodology, without
  hypotheses.

  The equation `concat(first(x), second(x)) = x` gives `concat` the role `eta first second` (D95):
  `first`, `second` and `concat` keep the generic labels (the meet of their arguments' labels).
  The session key is `second(kstring)` and the confirmations are `MAC(first(kstring), …)`, with
  `kstring = h(<Y^ex, pB^ea, A, B, X, Y>)` (initiator) or `h(<X^ey, pA^eb, A, B, X, Y>)` (responder).
  `MAC` is declared a MAC (D57): public, and a received MAC was made by an honest session (`honestMac`)
  or its key `first(kstring)` was publishable when it was received.

  The labels: a long-term key of `A` is corrupt once `Corrupt(A)` is logged; ephemeral exponents are
  never corrupt (the session-state reveals never fire: their premise `!SessionState(sid, ~x, $A)`
  swaps the actor and the exponent of the stored fact); their usage names the session's actor. The
  hash of a session key is also corrupt once a session that derived the key logged `BeforeExpire`
  (a reveal of its key).

  A known key of a session `s`: a session with the same key revealed it (it is `s` itself, or a
  matching session, as the keys fix the agents, the half-keys and the confirmations, hence the
  session identifiers), or the components of `kstring` are corrupt. Then the peer's half-key is
  not an honest one (its Diffie-Hellman value with the session's own exponent would not be corrupt),
  so there is no matching session, and the received confirmation was not made by an honest session:
  `first(kstring)` was publishable when `s` completed, so a long-term key of `A` or `B` was corrupted
  before that, hence before the expiry of `s` (an expiry follows a completion of `s`, and every
  completion of `s` received the same confirmation).
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import Distribution.examples.csf26_ac.Shared.ACUmThreePass
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace UM_three_pass

#tamarin_proof_traces roles [("MAC", Tamarin.Role.mac)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- The label of `A`'s long-term keys: corrupt once `Corrupt(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Corrupt A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "UMLtk", tag := "", data := some A }

/-- The usage of an ephemeral exponent: it names the session's actor. -/
def ephUsage (A : Bytes) : Usage := { type := "UMEph", tag := "", data := some A }

/-- The session `tid` derived the key `k`, at `j`. -/
def derived (tr : ExecTrace) (j : Nat) (tid k : Bytes) : Prop :=
  ∃ role, ActionAt tr j (LAction.user (Action.Complete tid role k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {j : Nat} {tid k : Bytes}
    (h : derived tr1 j tid k) : derived tr2 j tid k :=
  let ⟨r, h⟩ := h; ⟨r, actionAt_later hle h⟩

/-- Corrupt once a session that derived the key `k` logged `BeforeExpire` (a reveal of its key). -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i j, ActionAt tr i (LAction.user (Action.BeforeExpire tid)) ∧ derived tr j tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, j, hi, hj⟩ => ⟨tid, i, j, actionAt_later hle hi, derived_later hle hj⟩

/-- An honest MAC `MAC(k, m)`: a responder's confirmation (in its `Activate`), or an initiator's
    (in its `Complete`). -/
def honestMac (k m : Bytes) (tr : ExecTrace) : Prop :=
  (∃ i B A X Y, ActionAt tr i (LAction.user (Action.Activate
    ⟪pub "UM3", B, A, add(⟪pub "1", X⟫, ⟪pub "2", ⟪Y, MAC(k, m)⟫⟫)⟫))) ∨
  (∃ i A B X Y c key, ActionAt tr i (LAction.user (Action.Complete
    ⟪pub "UM3", A, B, add(add(⟪pub "1", X⟫, ⟪pub "2", ⟪Y, c⟫⟫), ⟪pub "3", MAC(k, m)⟫)⟫ (pub "I") key)))

theorem honestMac_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {k m : Bytes} (h : honestMac k m tr1) :
    honestMac k m tr2 := by
  rcases h with ⟨i, B, A, X, Y, h⟩ | ⟨i, A, B, X, Y, c, key, h⟩
  · exact .inl ⟨i, B, A, X, Y, actionAt_later hle h⟩
  · exact .inr ⟨i, A, B, X, Y, c, key, actionAt_later hle h⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  hashLabel x := revLabel (node "second" [node "h" [x]])
  macPred k m tr := honestMac k m tr.erase

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ k m tr1 tr2 _ _ hle h
    exact honestMac_later (Trace.erase.mono tr1 tr2 hle) h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A long-term key of `A`: fresh, with its label and usage. -/
def ltkOk (l A : Bytes) (tr : ProofTrace) : Prop :=
  isFresh l = true ∧ l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr

/-- An ephemeral exponent of a session of `A`: fresh, never corrupt. -/
def ephOk (e A : Bytes) (tr : ProofTrace) : Prop :=
  isFresh e = true ∧ e.Invariant tr ∧ e.label tr = Label.secret ∧ e.HasUsage (ephUsage A) tr

/-- The initiator's `kstring`. -/
def ksI (Y ex eb ea A B : Bytes) : Bytes :=
  h(⟪Y ^ₜ ex, (pub "g" ^ₜ eb) ^ₜ ea, A, B, pub "g" ^ₜ ex, Y⟫)

/-- The responder's `kstring`. -/
def ksR (X ey ea eb A B : Bytes) : Bytes :=
  h(⟪X ^ₜ ey, (pub "g" ^ₜ ea) ^ₜ eb, A, B, X, pub "g" ^ₜ ey⟫)

/-- The confirmation of the initiator `A` (to `B`), sent by the responder. -/
def macI (ks A B X Y : Bytes) : Bytes := MAC(first(ks), ⟪pub "I", A, B, X, Y⟫)

/-- The confirmation of the responder `B` (to `A`), sent by the initiator. -/
def macR (ks A B X Y : Bytes) : Bytes := MAC(first(ks), ⟪pub "R", B, A, Y, X⟫)

/-- The messages of a completed session of the initiator `A` and the responder `B`. -/
def comm (ks A B X Y : Bytes) : Bytes :=
  add(add(⟪pub "1", X⟫, ⟪pub "2", ⟪Y, macI ks A B X Y⟫⟫), ⟪pub "3", macR ks A B X Y⟫)

/-- A received confirmation: made by an honest session, or its key was publishable. -/
def macOk (k m : Bytes) (tr : ProofTrace) : Prop := honestMac k m tr.erase ∨ k.Publishable tr

/-- An initiator's session `sid` derived `k`. -/
def accI (sid k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ A B ex ea eb Y, sid = ⟪pub "UM3", A, B, comm (ksI Y ex eb ea A B) A B (pub "g" ^ₜ ex) Y⟫ ∧
    ephOk ex A tr ∧ ltkOk ea A tr ∧ ltkOk eb B tr ∧ isPub A = true ∧ isPub B = true ∧ IsNormal sig Y ∧
    Y.Publishable tr ∧ k = second(ksI Y ex eb ea A B) ∧
    macOk first(ksI Y ex eb ea A B) ⟪pub "I", A, B, pub "g" ^ₜ ex, Y⟫ tr ∧
    IsNormal sig (comm (ksI Y ex eb ea A B) A B (pub "g" ^ₜ ex) Y)

/-- A responder's session `sid` (actor `B`, peer `A`) derived `k`. -/
def accR (sid k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ B A ey ea eb X, sid = ⟪pub "UM3", B, A, comm (ksR X ey ea eb A B) A B X (pub "g" ^ₜ ey)⟫ ∧
    ephOk ey B tr ∧ ltkOk ea A tr ∧ ltkOk eb B tr ∧ isPub A = true ∧ isPub B = true ∧ IsNormal sig X ∧
    X.Publishable tr ∧ k = second(ksR X ey ea eb A B) ∧
    macOk first(ksR X ey ea eb A B) ⟪pub "R", B, A, pub "g" ^ₜ ey, X⟫ tr ∧
    IsNormal sig (comm (ksR X ey ea eb A B) A B X (pub "g" ^ₜ ey))

/-- A responder's first session identifier. -/
def actR (sid : Bytes) (tr : ProofTrace) : Prop :=
  ∃ B A ey ea eb X, sid = ⟪pub "UM3", B, A, add(⟪pub "1", X⟫,
      ⟪pub "2", ⟪pub "g" ^ₜ ey, macI (ksR X ey ea eb A B) A B X (pub "g" ^ₜ ey)⟫⟫)⟫ ∧
    ephOk ey B tr

/-- An initiator's first session identifier. -/
def actI (sid : Bytes) (tr : ProofTrace) : Prop :=
  ∃ A B ex, sid = ⟪pub "UM3", A, B, pub "g" ^ₜ ex⟫ ∧ ephOk ex A tr

/-! The `let`s of the original rules, which the printed rules write out (`@[simp]`, so that `simp [R]`
    finds them in the rule's actions and conclusions). -/

@[simp] def I_Complete.confB (σ : I_Complete.Vars) (_ : Vector Bytes I_Complete.nFresh) : Bytes :=
  MAC(first(h(⟪σ.Y ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y⟫)),
    ⟪pub "I", σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y⟫)
@[simp] def I_Complete.conf (σ : I_Complete.Vars) (_ : Vector Bytes I_Complete.nFresh) : Bytes :=
  MAC(first(h(⟪σ.Y ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y⟫)),
    ⟪pub "R", σ.B, σ.A, σ.Y, pub "g" ^ₜ σ.ex⟫)
@[simp] def I_Complete.key (σ : I_Complete.Vars) (_ : Vector Bytes I_Complete.nFresh) : Bytes :=
  second(h(⟪σ.Y ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y⟫))
@[simp] def I_Complete.sid (σ : I_Complete.Vars) (fr : Vector Bytes I_Complete.nFresh) : Bytes :=
  ⟪pub "UM3", σ.A, σ.B, add(add(⟪pub "1", pub "g" ^ₜ σ.ex⟫, ⟪pub "2", σ.Y, I_Complete.confB σ fr⟫),
    ⟪pub "3", I_Complete.conf σ fr⟫)⟫
@[simp] def R_Activate.conf (σ : R_Activate.Vars) (fr : Vector Bytes R_Activate.nFresh) : Bytes :=
  MAC(first(h(⟪σ.X ^ₜ R_Activate.ey fr, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ R_Activate.ey fr⟫)),
    ⟪pub "I", σ.A, σ.B, σ.X, pub "g" ^ₜ R_Activate.ey fr⟫)
@[simp] def R_Activate.sid (σ : R_Activate.Vars) (fr : Vector Bytes R_Activate.nFresh) : Bytes :=
  ⟪pub "UM3", σ.B, σ.A, add(⟪pub "1", σ.X⟫, ⟪pub "2", pub "g" ^ₜ R_Activate.ey fr, R_Activate.conf σ fr⟫)⟫
@[simp] def R_Complete.confA (σ : R_Complete.Vars) (_ : Vector Bytes R_Complete.nFresh) : Bytes :=
  MAC(first(h(⟪σ.X ^ₜ σ.ey, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.ey⟫)),
    ⟪pub "R", σ.B, σ.A, pub "g" ^ₜ σ.ey, σ.X⟫)
@[simp] def R_Complete.confB (σ : R_Complete.Vars) (_ : Vector Bytes R_Complete.nFresh) : Bytes :=
  MAC(first(h(⟪σ.X ^ₜ σ.ey, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.ey⟫)),
    ⟪pub "I", σ.A, σ.B, σ.X, pub "g" ^ₜ σ.ey⟫)
@[simp] def R_Complete.key (σ : R_Complete.Vars) (_ : Vector Bytes R_Complete.nFresh) : Bytes :=
  second(h(⟪σ.X ^ₜ σ.ey, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.ey⟫))
@[simp] def R_Complete.sid (σ : R_Complete.Vars) (fr : Vector Bytes R_Complete.nFresh) : Bytes :=
  ⟪pub "UM3", σ.B, σ.A, add(add(⟪pub "1", σ.X⟫, ⟪pub "2", pub "g" ^ₜ σ.ey, R_Complete.confB σ fr⟫),
    ⟪pub "3", R_Complete.confA σ fr⟫)⟫

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => ltkOk l A tr
    | .Pk A p => ∃ l, p = pub "g" ^ₜ l ∧ ltkOk l A tr
    | .I_Act ex A _ => ephOk ex A tr
    | .SessionState _ A _ => isPub A = true
    | .SessionKey sid A k => k.Invariant tr ∧ (∃ x, k = node "second" [node "h" [x]]) ∧
        (∃ j, derived tr.erase j sid k) ∧ ∃ B c, sid = ⟪pub "UM3", A, B, c⟫
    | .I_Comp sid => ∃ j role k, ActionAt tr.erase j (LAction.user (Action.Complete sid role k))
    | .R_Act ey B _ X => ephOk ey B tr ∧ IsNormal sig X ∧ X.Publishable tr
    | .R_Comp sid => ∃ j role k, ActionAt tr.erase j (LAction.user (Action.Complete sid role k))
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    have lift : ∀ {l A : Bytes}, ltkOk l A tr1 → ltkOk l A tr2 := fun h => ⟨h.1, lift3 hle h.2⟩
    have liftE : ∀ {e A : Bytes}, ephOk e A tr1 → ephOk e A tr2 := fun h => ⟨h.1, lift3 hle h.2⟩
    cases f with
    | Ltk A l => exact lift h
    | Pk A p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift h⟩
    | I_Act ex A _ => exact liftE h
    | SessionState _ A _ => exact h
    | SessionKey sid A k =>
      obtain ⟨hk, hx, ⟨j, hj⟩, hs⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, ⟨j, derived_later he hj⟩, hs⟩
    | I_Comp sid => obtain ⟨j, r, k, h⟩ := h; exact ⟨j, r, k, actionAt_later he h⟩
    | R_Act ey B _ X => exact ⟨liftE h.1, h.2.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.2⟩
    | R_Comp sid => obtain ⟨j, r, k, h⟩ := h; exact ⟨j, r, k, actionAt_later he h⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Complete sid role k => k.Invariant tr ∧ LAction.user (Action.Sid sid) ∈ acts ∧
        ((role = pub "I" ∧ accI sid k tr) ∨ (role = pub "R" ∧ accR sid k tr))
    | .Activate sid => actI sid tr ∨ actR sid tr
    | .Sid sid => actI sid tr ∨ actR sid tr ∨ (∃ k, accI sid k tr) ∨ (∃ k, accR sid k tr)
    | .SidUpdated sid => (∃ A B X, sid = ⟪pub "UM3", A, B, ⟪pub "1", X⟫⟫) ∨
        (∃ B A X c, sid = ⟪pub "UM3", B, A, add(⟪pub "1", X⟫, ⟪pub "2", c⟫)⟫)
    | .Expire sid => ∃ j role k, ActionAt tr.erase j (LAction.user (Action.Complete sid role k))
    | .BeforeExpire sid => LAction.user (Action.SessionKeyReveal sid) ∈ acts ∨
        ∃ A B c, sid = ⟪pub "UM3", A, B, c⟫ ∧ LAction.user (Action.Corrupt A) ∈ acts
    | _ => True

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

/-! ## Messages and Diffie-Hellman values (as in `UMOnePassFixProofs`) -/

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_reservedAC sig_knownAC rfl (by decide) (by decide)
theorem efirst (xs : List Bytes) : app sig "first" xs = node "first" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem esecond (xs : List Bytes) : app sig "second" xs = node "second" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem emac (xs : List Bytes) : app sig "MAC" xs = node "MAC" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem eexp (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e
theorem mac_role : AppRoles.role "MAC" = some .mac := rfl

theorem key_node (x : Bytes) : second(h(x)) = node "second" [node "h" [x]] := by rw [eh, esecond]

theorem ltk_ne : ∀ {A : Bytes}, ltkUsage A ≠ Usage.nothing := by intro A; simp [ltkUsage, Usage.nothing]
theorem eph_ne : ∀ {A : Bytes}, ephUsage A ≠ Usage.nothing := by intro A; simp [ephUsage, Usage.nothing]

/-- `first` and `second` have the generic shape: `f(y)` has `y`'s label (D95). -/
theorem gen_corrupt {f : String} (hf : f = "first" ∨ f = "second") (y : Bytes) (tr : ProofTrace) (trL : ExecTrace) :
    ((node f [y]).label tr).IsCorrupt trL ↔ (y.label tr).IsCorrupt trL := by
  have hr : f ∉ reserved := by rcases hf with rfl | rfl <;> decide
  have hro : AppRoles.role f = none := by rcases hf with rfl | rfl <;> rfl
  have hp : AppRoles.priv f = false := by rcases hf with rfl | rfl <;> rfl
  rw [node_label, labelRule_generic hr hro hp]
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet]
  exact ⟨fun h => h.1, fun h => ⟨h, Label.isCorrupt_pub _⟩⟩

theorem gen_Invariant {f : String} (hf : f = "first" ∨ f = "second") {y : Bytes} {tr : ProofTrace}
    (hy : y.Invariant tr) : (node f [y]).Invariant tr := by
  have hr : f ∉ reserved := by rcases hf with rfl | rfl <;> decide
  have hro : AppRoles.role f = none := by rcases hf with rfl | rfl <;> rfl
  have hp : AppRoles.priv f = false := by rcases hf with rfl | rfl <;> rfl
  refine node_Invariant_other ?_ (by simpa using hy)
  rw [shape_of_not_reserved hr, hro]
  simp [hp]

theorem gen_args_Invariant {f : String} {y : Bytes} {tr : ProofTrace} (h : (node f [y]).Invariant tr) :
    y.Invariant tr := ((node_Invariant f [y] tr).1 h).1 y (by simp)

theorem gx_eq (hbd : BytesDisjoint) {x : Bytes} (hx : x.view? AppF = none) :
    pub "g" ^ₜ x = node "exp" [pub "g", x] := by
  rw [eexp]; exact mkExp_atom (hbd.app_lit _) (ne_one_of_view hx)

/-- `g^l` is publishable for a key `l` with an exact usage, or itself publishable. -/
theorem gx_publishable (hbd : BytesDisjoint) {l : Bytes} {L : Label} {u : Usage} {tr : ProofTrace}
    (h : l.Invariant tr ∧ l.label tr = L ∧ l.HasUsage u tr) (hu : u ≠ Usage.nothing) :
    (pub "g" ^ₜ l).Publishable tr := by
  rcases h.2.2 with hu' | hp
  · have hlv := view_of_usage hu' hu
    rw [gx_eq hbd hlv]
    exact exp_atom_publishable (pub_publishable "g" tr) h.1 (dhFactors_of_none hlv)
  · rw [eexp]; exact mkExp_publishable (dhDropAt_default (fun _ => rfl) tr) (pub_publishable "g" tr) ⟨h.1, hp⟩

/-- `(g^a)^b = g^(a*b)` for atoms. -/
theorem dhOf_eq (hbd : BytesDisjoint) {a b : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none) :
    (pub "g" ^ₜ a) ^ₜ b = node "exp" [pub "g", mkMult [a, b]] := by
  obtain ⟨x, y, hM⟩ := mult_node_of_atoms ha hb
  rw [gx_eq hbd ha, eexp, mkExp_exp (ne_one_of_view hb) (by rw [hM]; exact node_ne_one_of (by decide))]

/-- `g^x = g^l` for an atom `x` gives `x = l`. -/
theorem gx_left (hbd : BytesDisjoint) {x l : Bytes} (hx : x.view? AppF = none)
    (h : pub "g" ^ₜ x = pub "g" ^ₜ l) : x = l := by
  have hg : (pub "g").view? AppF = none := hbd.app_lit _
  rw [gx_eq hbd hx, eexp] at h
  by_cases hl : l = node "one" []
  · subst hl
    unfold mkExp at h
    simp only [↓reduceIte] at h
    have := congrArg (fun b => b.view? AppF) h
    simp only [view_node, hg] at this
    cases this
  · rw [mkExp_atom hg hl] at h
    have := (node_inj h).2
    simpa using this

theorem dhOf_Invariant {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (a ^ₜ b).Invariant tr := by
  rw [eexp]; exact mkExp_Invariant ha hb

/-- A corrupt `(g^y)^x`: one of the two exponents is corrupt. -/
theorem dh_corrupt (hbd : BytesDisjoint) {x y : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (hx : x.view? AppF = none) (hy : y.view? AppF = none)
    (h : (((pub "g" ^ₜ y) ^ₜ x).label tr).IsCorrupt trL) :
    (x.label tr).IsCorrupt trL ∨ (y.label tr).IsCorrupt trL := by
  rw [dhOf_eq hbd hy hx] at h
  exact exp_mult_corrupt (dhFactors_of_none hx) (dhFactors_of_none hy) h

theorem hash_Invariant {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (node "h" [x]).Invariant tr :=
  (node_Invariant "h" [x] tr).2 ⟨by simpa using hx, by rw [shape_hash_eq]; intro h; exact h.elim⟩

theorem hash_label (x : Bytes) (tr : ProofTrace) :
    (node "h" [x]).label tr = ((Label.ofProp (AppPreds.commit (x.usage tr))).join (x.label tr)).join
      (revLabel (node "second" [node "h" [x]])) := by
  rw [node_label]
  unfold labelRule
  rw [if_neg (by decide)]
  rfl

/-- A public name is not a fresh value. -/
theorem pub_fresh {b : Bytes} (hp : isPub b = true) (hf : isFresh b = true) : False := by
  cases hv : b.view? Random.BytesPart.Functor with
  | none => simp [isFresh, hv] at hf
  | some v =>
    have hb : b = freshValue v.timestamp v.size := by
      have := Bytes.pack_view? Random.BytesPart.Functor b
      rw [hv] at this
      simp only at this
      rw [← this]
      cases v; rfl
    rw [hb] at hp
    simp [isPub, bytes_disjoint.lit_rnd] at hp

/-! ### Normal values -/

theorem nPub (s : String) : IsNormal sig (pub s) := IsNormal.pub _ (isPub_pub s)

theorem nApp1 {f : String} {a : Bytes} (ha : IsNormal sig a) (h : sig.hasSym f 1 = true) :
    IsNormal sig (app sig f [a]) :=
  IsNormal.app f [a] h (by simp [ha])

theorem nApp2 {f : String} {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) (h : sig.hasSym f 2 = true) :
    IsNormal sig (app sig f [a, b]) :=
  IsNormal.app f [a, b] h (by simp [ha, hb])

theorem nTupC {a b : Bytes} {r : List Bytes} (ha : IsNormal sig a) (hr : IsNormal sig (tuple sig (b :: r))) :
    IsNormal sig (tuple sig (a :: b :: r)) :=
  nApp2 (f := "pair") ha hr (by decide)

theorem nTup1 {a : Bytes} (ha : IsNormal sig a) : IsNormal sig (tuple sig [a]) := ha

theorem nExp {a e : Bytes} (ha : IsNormal sig a) (he : IsNormal sig e) : IsNormal sig (a ^ₜ e) :=
  nApp2 ha he (by decide)
theorem nT2 {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) : IsNormal sig ⟪a, b⟫ := nTupC ha (nTup1 hb)
theorem nT4 {a b c d : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) (hc : IsNormal sig c)
    (hd : IsNormal sig d) : IsNormal sig ⟪a, b, c, d⟫ := nTupC ha (nTupC hb (nT2 hc hd))
theorem nT5 {a b c d e : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) (hc : IsNormal sig c)
    (hd : IsNormal sig d) (he : IsNormal sig e) : IsNormal sig ⟪a, b, c, d, e⟫ := nTupC ha (nT4 hb hc hd he)
theorem nT6 {a b c d e f : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) (hc : IsNormal sig c)
    (hd : IsNormal sig d) (he : IsNormal sig e) (hf : IsNormal sig f) : IsNormal sig ⟪a, b, c, d, e, f⟫ :=
  nTupC ha (nT5 hb hc hd he hf)
theorem nMac {k m : Bytes} (hk : IsNormal sig k) (hm : IsNormal sig m) : IsNormal sig MAC(k, m) :=
  nApp2 hk hm (by decide)
theorem nFirst {x : Bytes} (hx : IsNormal sig x) : IsNormal sig first(x) := nApp1 hx (by decide)
theorem nUnion {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) : IsNormal sig add(a, b) :=
  nApp2 ha hb (by decide)
theorem nH {x : Bytes} (hx : IsNormal sig x) : IsNormal sig h(x) := nApp1 hx (by decide)
theorem nG {x : Bytes} (hx : IsNormal sig x) : IsNormal sig (pub "g" ^ₜ x) := nExp (nPub _) hx

theorem nComm {ks A B X Y : Bytes} (hks : IsNormal sig ks) (hA : IsNormal sig A) (hB : IsNormal sig B)
    (hX : IsNormal sig X) (hY : IsNormal sig Y) : IsNormal sig (comm ks A B X Y) :=
  nUnion (nUnion (nT2 (nPub _) hX) (nT2 (nPub _) (nT2 hY (nMac (nFirst hks) (nT5 (nPub _) hA hB hX hY)))))
    (nT2 (nPub _) (nMac (nFirst hks) (nT5 (nPub _) hB hA hY hX)))

theorem nKsI {Y ex eb ea A B : Bytes} (hY : IsNormal sig Y) (hex : IsNormal sig ex) (heb : IsNormal sig eb)
    (hea : IsNormal sig ea) (hA : IsNormal sig A) (hB : IsNormal sig B) : IsNormal sig (ksI Y ex eb ea A B) :=
  nH (nT6 (nExp hY hex) (nExp (nG heb) hea) hA hB (nG hex) hY)

theorem nKsR {X ey ea eb A B : Bytes} (hX : IsNormal sig X) (hey : IsNormal sig ey) (hea : IsNormal sig ea)
    (heb : IsNormal sig eb) (hA : IsNormal sig A) (hB : IsNormal sig B) : IsNormal sig (ksR X ey ea eb A B) :=
  nH (nT6 (nExp hX hey) (nExp (nG hea) heb) hA hB hX (nG hey))

/-! ## The rules keep the invariant -/

abbrev noL : (Bytes → Label) × Usage := (fun _ => Label.pub, Usage.nothing)

theorem reg_ok (hbd : BytesDisjoint) :
    RuleInvF Register_key_honest (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  have h0 := hfr 0 (by decide)
  have p0 := hpos 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, Register_key_honest, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have hl : ltkOk fr[0] σ.A tr' := ⟨p0.1, lift3 hle h0⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_key_honest, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hl
    · exact ⟨fr[0], rfl, hl⟩
  · intro m hm
    simp only [Register_key_honest, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd hl.2 ltk_ne⟩

theorem iact_ok (hbd : BytesDisjoint) :
    RuleInvF I_Activate (fun σ _ => (fun _ => Label.secret, ephUsage σ.A)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ _
  simp only [I_Activate] at hwf
  have h0 := hfr 0 (by decide)
  have p0 := hpos 0 (by decide)
  have he : ephOk fr[0] σ.A tr := ⟨p0.1, h0⟩
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_Activate, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .inl ⟨σ.A, σ.B, fr[0], rfl, he⟩
    · exact .inl ⟨σ.A, σ.B, fr[0], rfl, he⟩
    · trivial
  have he' : ephOk fr[0] σ.A tr' := ⟨p0.1, lift3 hle h0⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [I_Activate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact he'
    · exact hwf.1
  · intro m hm
    simp only [I_Activate, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd he'.2 eph_ne⟩

theorem icomp_ok (hbd : BytesDisjoint) : RuleInvF I_Complete (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  simp only [I_Complete] at hwf
  obtain ⟨hexf, hA, hB, hYn, hebf, heaf⟩ := hwf
  simp only [I_Complete, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨he, hin, hla, l, hpl, hlb⟩ := hprems
  obtain rfl := gx_left hbd (view_of_fresh hbd hebf) hpl
  have hin' := tuple_args_publishableAC sig_knownAC rfl hin (by simp)
  have hY : σ.Y.Publishable tr := hin' _ (by simp)
  have hcB := hin' (I_Complete.confB σ fr) (by simp)
  have hmac : macOk first(ksI σ.Y σ.ex σ.eb σ.ea σ.A σ.B) ⟪pub "I", σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y⟫ tr := by
    simp only [I_Complete.confB, emac] at hcB
    exact mac_inv mac_role (by decide) hcB
  have hgb := gx_publishable hbd hlb.2 ltk_ne
  have hgx := gx_publishable hbd he.2 eph_ne
  have hxI : ⟪σ.Y ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y⟫.Invariant tr :=
    tuple_InvariantAC sig_knownAC rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant hY.1 he.2.1, dhOf_Invariant hgb.1 hla.2.1, (isPub_publishable hA tr).1,
        (isPub_publishable hB tr).1, hgx.1, hY.1⟩)
  have hks : (ksI σ.Y σ.ex σ.eb σ.ea σ.A σ.B).Invariant tr := by rw [ksI, eh]; exact hash_Invariant hxI
  have hk : (second(ksI σ.Y σ.ex σ.eb σ.ea σ.A σ.B)).Invariant tr := by
    rw [esecond]; exact gen_Invariant (.inr rfl) hks
  have hn : IsNormal sig (comm (ksI σ.Y σ.ex σ.eb σ.ea σ.A σ.B) σ.A σ.B (pub "g" ^ₜ σ.ex) σ.Y) := by
    have nA := IsNormal.pub (sig := sig) _ hA
    have nB := IsNormal.pub (sig := sig) _ hB
    have nex := IsNormal.fresh (sig := sig) _ hexf
    exact nComm (nKsI hYn nex (IsNormal.fresh _ hebf) (IsNormal.fresh _ heaf) nA nB) nA nB (nG nex) hYn
  have hacc : accI (I_Complete.sid σ fr) (I_Complete.key σ fr) tr :=
    ⟨σ.A, σ.B, σ.ex, σ.ea, σ.eb, σ.Y, rfl, he, hla, hlb, hA, hB, hYn, hY, rfl, hmac, hn⟩
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_Complete, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨hk, by simp [I_Complete], .inl ⟨rfl, hacc⟩⟩
    · exact .inl ⟨σ.A, σ.B, _, rfl⟩
    · exact .inr (.inr (.inl ⟨_, hacc⟩))
  have hj := actionAt_of_loggedAt hlog
    (a := Action.Complete (I_Complete.sid σ fr) (pub "I") (I_Complete.key σ fr)) (by simp [I_Complete])
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [I_Complete, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, _, _, hj⟩
    · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, key_node _⟩, ⟨tr.length, _, hj⟩, σ.B, _, rfl⟩
  · intro m hm
    simp only [I_Complete, List.mem_singleton] at hm
    subst hm
    have hks' := Bytes.Invariant.mono_fast _ _ _ hle hks
    simp only [I_Complete.conf, emac]
    refine mac_publishable mac_role (by decide) ?_ ?_ (.inl (.inr ⟨tr.length, σ.A, σ.B, _, σ.Y, _, _, hj⟩))
    · rw [efirst]; exact gen_Invariant (.inl rfl) hks'
    · exact tuple_InvariantAC sig_knownAC rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(pub_publishable _ _).1, (isPub_publishable hB tr').1, (isPub_publishable hA tr').1,
          (Bytes.Publishable.mono_fast _ _ _ hle hY).1, (Bytes.Publishable.mono_fast _ _ _ hle hgx).1⟩)⟩

theorem iexp_ok : RuleInv I_Expire (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.I_Comp σ.sid))) (by simp [I_Expire])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [I_Expire], by simp [I_Expire]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [I_Expire, List.mem_singleton] at ha
  subst ha
  exact h⟩

theorem rexp_ok : RuleInv R_Expire (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.R_Comp σ.sid))) (by simp [R_Expire])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [R_Expire], by simp [R_Expire]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [R_Expire, List.mem_singleton] at ha
  subst ha
  exact h⟩

theorem ract_ok (hbd : BytesDisjoint) :
    RuleInvF R_Activate (fun σ _ => (fun _ => Label.secret, ephUsage σ.B)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  simp only [R_Activate] at hwf
  obtain ⟨hXn, hB, hebf, hA, heaf⟩ := hwf
  simp only [R_Activate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨hX, hlb, l, hpl, hla⟩ := hprems
  obtain rfl := gx_left hbd (view_of_fresh hbd heaf) hpl
  have h0 := hfr 0 (by decide)
  have p0 := hpos 0 (by decide)
  have he : ephOk fr[0] σ.B tr := ⟨p0.1, h0⟩
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [R_Activate, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .inr ⟨σ.B, σ.A, fr[0], σ.ea, σ.eb, σ.X, rfl, he⟩
    · exact .inr (.inl ⟨σ.B, σ.A, fr[0], σ.ea, σ.eb, σ.X, rfl, he⟩)
    · trivial
  have he' : ephOk fr[0] σ.B tr' := ⟨p0.1, lift3 hle h0⟩
  have hX' := Bytes.Publishable.mono_fast _ _ _ hle hX
  have hgy := gx_publishable hbd he'.2 eph_ne
  have hga := gx_publishable hbd (lift3 hle hla.2) ltk_ne
  have hj := actionAt_of_loggedAt hlog (a := Action.Activate (R_Activate.sid σ fr)) (by simp [R_Activate])
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [R_Activate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨he', hXn, hX'⟩
    · exact hA
  · intro m hm
    simp only [R_Activate, List.mem_singleton] at hm
    subst hm
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hgy, ?_⟩
    have hxR : ⟪σ.X ^ₜ fr[0], (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ fr[0]⟫.Invariant tr' :=
      tuple_InvariantAC sig_knownAC rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨dhOf_Invariant hX'.1 he'.2.1, dhOf_Invariant hga.1 (lift3 hle hlb.2).1, (isPub_publishable hA tr').1,
          (isPub_publishable hB tr').1, hX'.1, hgy.1⟩)
    simp only [R_Activate.conf, emac]
    refine mac_publishable mac_role (by decide) ?_ ?_ (.inl (.inl ⟨tr.length, σ.B, σ.A, σ.X, _, hj⟩))
    · rw [efirst]
      have h2 := hash_Invariant hxR
      rw [← eh] at h2
      exact gen_Invariant (.inl rfl) h2
    · exact tuple_InvariantAC sig_knownAC rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(pub_publishable _ _).1, (isPub_publishable hA tr').1, (isPub_publishable hB tr').1, hX'.1, hgy.1⟩)⟩

theorem rcomp_ok (hbd : BytesDisjoint) : RuleInvF R_Complete (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  simp only [R_Complete] at hwf
  obtain ⟨heyf, hB, hA, hXn, heaf, hebf⟩ := hwf
  simp only [R_Complete, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨⟨he, -, hX⟩, hcA, hlb, l, hpl, hla⟩ := hprems
  obtain rfl := gx_left hbd (view_of_fresh hbd heaf) hpl
  have hmac : macOk first(ksR σ.X σ.ey σ.ea σ.eb σ.A σ.B) ⟪pub "R", σ.B, σ.A, pub "g" ^ₜ σ.ey, σ.X⟫ tr := by
    simp only [R_Complete.confA, emac] at hcA
    exact mac_inv mac_role (by decide) hcA
  have hga := gx_publishable hbd hla.2 ltk_ne
  have hgy := gx_publishable hbd he.2 eph_ne
  have hxR : ⟪σ.X ^ₜ σ.ey, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.ey⟫.Invariant tr :=
    tuple_InvariantAC sig_knownAC rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant hX.1 he.2.1, dhOf_Invariant hga.1 hlb.2.1, (isPub_publishable hA tr).1,
        (isPub_publishable hB tr).1, hX.1, hgy.1⟩)
  have hks : (ksR σ.X σ.ey σ.ea σ.eb σ.A σ.B).Invariant tr := by rw [ksR, eh]; exact hash_Invariant hxR
  have hk : (second(ksR σ.X σ.ey σ.ea σ.eb σ.A σ.B)).Invariant tr := by
    rw [esecond]; exact gen_Invariant (.inr rfl) hks
  have hn : IsNormal sig (comm (ksR σ.X σ.ey σ.ea σ.eb σ.A σ.B) σ.A σ.B σ.X (pub "g" ^ₜ σ.ey)) := by
    have nA := IsNormal.pub (sig := sig) _ hA
    have nB := IsNormal.pub (sig := sig) _ hB
    have ney := IsNormal.fresh (sig := sig) _ heyf
    exact nComm (nKsR hXn ney (IsNormal.fresh _ heaf) (IsNormal.fresh _ hebf) nA nB) nA nB hXn (nG ney)
  have hacc : accR (R_Complete.sid σ fr) (R_Complete.key σ fr) tr :=
    ⟨σ.B, σ.A, σ.ey, σ.ea, σ.eb, σ.X, rfl, he, hla, hlb, hA, hB, hXn, hX, rfl, hmac, hn⟩
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [R_Complete, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨hk, by simp [R_Complete], .inr ⟨rfl, hacc⟩⟩
    · exact .inr ⟨σ.B, σ.A, σ.X, _, rfl⟩
    · exact .inr (.inr (.inr ⟨_, hacc⟩))
  have hj := actionAt_of_loggedAt hlog
    (a := Action.Complete (R_Complete.sid σ fr) (pub "R") (R_Complete.key σ fr)) (by simp [R_Complete])
  refine ⟨?_, by simp [R_Complete]⟩
  intro c hc
  simp only [R_Complete, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨_, _, _, hj⟩
  · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, key_node _⟩, ⟨tr.length, _, hj⟩, σ.A, _, rfl⟩⟩

theorem cltk_ok : RuleInv Corrupt_Ltk (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Corrupt_Ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ea))) (by simp [Corrupt_Ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨-, hl, hlab, -⟩ := hp
  refine ⟨by simp [Corrupt_Ltk], ?_⟩
  intro m hm
  simp only [Corrupt_Ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Corrupt σ.A) (by simp [Corrupt_Ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem css_ok : RuleInv Corrupt_SessionState (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.SessionState σ.sid σ.x σ.A)))
    (by simp [Corrupt_SessionState])
  simp only [Prem.fact, stateInv_user] at hp
  simp only [Corrupt_SessionState] at hwf
  exact (pub_fresh hp hwf.2.1).elim⟩

theorem rss_ok : RuleInv Reveal_SessionState (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.SessionState σ.sid σ.x σ.A)))
    (by simp [Reveal_SessionState])
  simp only [Prem.fact, stateInv_user] at hp
  simp only [Reveal_SessionState] at hwf
  exact (pub_fresh hp hwf.2.1).elim⟩

/-- A revealed session key: its label is corrupt once the reveal (`BeforeExpire`) is logged. -/
theorem key_reveal {tr tr' : ProofTrace} (hle : tr ≤ tr') {sid A k : Bytes} {i : Nat}
    (h : FactInv.inv (Fact.SessionKey sid A k) tr)
    (hi : ActionAt tr'.erase i (LAction.user (Action.BeforeExpire sid))) : k.Publishable tr' := by
  obtain ⟨hk, ⟨x, hkx⟩, ⟨j, hj⟩, -⟩ := h
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  have he := Trace.erase.mono tr tr' hle
  intro trL hleL _
  rw [hkx, gen_corrupt (.inr rfl), hash_label]
  simp only [Label.isCorrupt_join]
  right
  rw [← hkx]
  exact ⟨sid, i, j, actionAt_later hleL hi, derived_later hleL (derived_later he hj)⟩

theorem csk_ok : RuleInv Corrupt_SessionKey (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SessionKey σ.sid σ.A σ.k))) (by simp [Corrupt_SessionKey])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨B, c, hs'⟩ := h.2.2.2
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Corrupt_SessionKey, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact .inr ⟨σ.A, B, c, hs', by simp [Corrupt_SessionKey]⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Corrupt_SessionKey], ?_⟩
  intro m hm
  simp only [Corrupt_SessionKey, List.mem_singleton] at hm
  subst hm
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.BeforeExpire σ.sid) (by simp [Corrupt_SessionKey])
  exact key_reveal hle h hi⟩

theorem rsk_ok : RuleInv Reveal_SessionKey (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SessionKey σ.sid σ.A σ.k))) (by simp [Reveal_SessionKey])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Reveal_SessionKey, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact .inl (by simp [Reveal_SessionKey])
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_SessionKey], ?_⟩
  intro m hm
  simp only [Reveal_SessionKey, List.mem_singleton] at hm
  subst hm
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.BeforeExpire σ.sid) (by simp [Reveal_SessionKey])
  exact key_reveal hle h hi⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, reg_ok hbd⟩
  · exact ⟨_, iact_ok hbd⟩
  · exact ⟨_, icomp_ok hbd⟩
  · exact ⟨_, iexp_ok.toF⟩
  · exact ⟨_, ract_ok hbd⟩
  · exact ⟨_, rcomp_ok hbd⟩
  · exact ⟨_, rexp_ok.toF⟩
  · exact ⟨_, cltk_ok.toF⟩
  · exact ⟨_, css_ok.toF⟩
  · exact ⟨_, csk_ok.toF⟩
  · exact ⟨_, rss_ok.toF⟩
  · exact ⟨_, rsk_ok.toF⟩

/-! ## Session identifiers: unions of tagged pairs -/

theorem eu (xs : List Bytes) : app sig "add" xs = (mkUnionN "add") xs :=
  app_acN' sig_multiset (by decide) (by decide) (by decide) sig_ac rfl (by decide) xs

theorem pair_node (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := tuple_cons_of_free pair_free a b []

theorem pair_flat (a b : Bytes) : (unionArgsN "add") ⟪a, b⟫ = [⟪a, b⟫] := by
  rw [pair_node]; exact unionArgsN_node (by decide)

theorem pair_ne_union (a b : Bytes) (xs : List Bytes) : ⟪a, b⟫ ≠ node "add" xs := by
  rw [pair_node]; intro h; have := (node_inj h).1; simp at this

theorem tuple2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  rw [pair_node, pair_node] at h; simpa using (node_inj h).2

theorem gx_flat (hbd : BytesDisjoint) {ex : Bytes} (hex : isFresh ex = true) :
    (unionArgsN "add") (pub "g" ^ₜ ex) = [pub "g" ^ₜ ex] := by
  rw [gx_eq hbd (view_of_fresh hbd hex)]; exact unionArgsN_node (by decide)

theorem gx_ne_union (hbd : BytesDisjoint) {ex : Bytes} (hex : isFresh ex = true) (xs : List Bytes) :
    pub "g" ^ₜ ex ≠ node "add" xs := by
  rw [gx_eq hbd (view_of_fresh hbd hex)]; intro h; have := (node_inj h).1; simp at this

theorem gx_ne_pair (hbd : BytesDisjoint) {ex a b : Bytes} (hex : isFresh ex = true) : pub "g" ^ₜ ex ≠ ⟪a, b⟫ := by
  rw [gx_eq hbd (view_of_fresh hbd hex), pair_node]; intro h; have := (node_inj h).1; simp at this

/-- The elements of a completed session's messages. -/
def elems (ks A B X Y : Bytes) : List Bytes :=
  [⟪pub "1", X⟫, ⟪pub "2", ⟪Y, macI ks A B X Y⟫⟫, ⟪pub "3", macR ks A B X Y⟫]

/-- A union of three tagged pairs. -/
theorem u3_eq (a b c : Bytes) : add(add(⟪pub "1", a⟫, ⟪pub "2", b⟫), ⟪pub "3", c⟫) =
    node "add" ([⟪pub "1", a⟫, ⟪pub "2", b⟫, ⟪pub "3", c⟫].mergeSort ule) := by
  rw [eu, eu, mkUnionN3 (pair_flat _ _) (pair_flat _ _) (pair_flat _ _)]
  exact mkUnionN_flat (by simp [pair_flat]) (by simp)

theorem comm_eq (ks A B X Y : Bytes) :
    comm ks A B X Y = node "add" ((elems ks A B X Y).mergeSort ule) := by
  unfold comm; rw [u3_eq]; rfl

/-- A union of two tagged pairs. -/
theorem u2_eq (a b : Bytes) :
    add(⟪pub "1", a⟫, ⟪pub "2", b⟫) = node "add" ([⟪pub "1", a⟫, ⟪pub "2", b⟫].mergeSort ule) := by
  rw [eu]; exact mkUnionN_flat (by simp [pair_flat]) (by simp)

theorem u2_ne_gx (hbd : BytesDisjoint) {a b ex : Bytes} (hex : isFresh ex = true) :
    add(⟪pub "1", a⟫, ⟪pub "2", b⟫) ≠ pub "g" ^ₜ ex := by
  rw [u2_eq, gx_eq hbd (view_of_fresh hbd hex)]; intro h; have := (node_inj h).1; simp at this

theorem comm_ne_u2 {ks A B X Y a b : Bytes} : comm ks A B X Y ≠ add(⟪pub "1", a⟫, ⟪pub "2", b⟫) := by
  rw [comm_eq, u2_eq]; intro h
  have := congrArg List.length (node_inj h).2
  rw [List.length_mergeSort, List.length_mergeSort] at this
  simp [elems] at this

theorem comm_ne_pair {ks A B X Y a b : Bytes} : comm ks A B X Y ≠ ⟪a, b⟫ := by
  rw [comm_eq]; exact fun h => pair_ne_union _ _ _ h.symm

theorem comm_nu {ks A B X Y : Bytes} : ∀ e ∈ (unionArgsN "add") (comm ks A B X Y), ∀ xs, e ≠ node "add" xs := by
  intro e he xs
  rw [comm_eq, unionArgsN_self] at he
  have he' := (List.mergeSort_perm _ ule).subset he
  simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at he'
  rcases he' with rfl | rfl | rfl <;> exact pair_ne_union _ _ _

theorem u2_nu {a b : Bytes} : ∀ e ∈ (unionArgsN "add") add(⟪pub "1", a⟫, ⟪pub "2", b⟫), ∀ xs, e ≠ node "add" xs := by
  intro e he xs
  rw [u2_eq, unionArgsN_self] at he
  have he' := (List.mergeSort_perm _ ule).subset he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
  rcases he' with rfl | rfl <;> exact pair_ne_union _ _ _

theorem gx_nu (hbd : BytesDisjoint) {ex : Bytes} (hex : isFresh ex = true) :
    ∀ e ∈ (unionArgsN "add") (pub "g" ^ₜ ex), ∀ xs, e ≠ node "add" xs := by
  rw [gx_flat hbd hex]; intro e he xs; simp only [List.mem_singleton] at he; subst he
  exact gx_ne_union hbd hex xs

theorem mem_comm {ks A B X Y e : Bytes} (h : e ∈ elems ks A B X Y) : e ∈ (unionArgsN "add") (comm ks A B X Y) := by
  rw [comm_eq, unionArgsN_self]; exact (List.mergeSort_perm _ ule).symm.subset h

theorem mem_comm1 {ks A B X Y : Bytes} : ⟪pub "1", X⟫ ∈ (unionArgsN "add") (comm ks A B X Y) :=
  mem_comm (by simp [elems])

theorem mem_comm2 {ks A B X Y : Bytes} : ⟪pub "2", ⟪Y, macI ks A B X Y⟫⟫ ∈ (unionArgsN "add") (comm ks A B X Y) :=
  mem_comm (by simp [elems])

theorem mem_u2 {a b : Bytes} : ⟪pub "2", b⟫ ∈ (unionArgsN "add") add(⟪pub "1", a⟫, ⟪pub "2", b⟫) := by
  rw [u2_eq, unionArgsN_self]; exact (List.mergeSort_perm _ ule).symm.subset (by simp)

/-- Two unions of two tagged pairs are equal only with the same elements. -/
theorem u2_inj {a b a' b' : Bytes} (h : add(⟪pub "1", a⟫, ⟪pub "2", b⟫) = add(⟪pub "1", a'⟫, ⟪pub "2", b'⟫)) :
    a = a' ∧ b = b' := by
  rw [eu, eu] at h
  have hp := mkUnionN_flat_inj (by simp [pair_flat]) (by simp [pair_flat]) (by simp) (by simp) h
  have h1 := hp.subset (show ⟪pub "1", a⟫ ∈ [⟪pub "1", a⟫, ⟪pub "2", b⟫] by simp)
  have h2 := hp.subset (show ⟪pub "2", b⟫ ∈ [⟪pub "1", a⟫, ⟪pub "2", b⟫] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd (tuple2_inj h2).1 (pub_ne (by decide))
    · exact ⟨(tuple2_inj h1).2, (tuple2_inj h2).2⟩
  · exact absurd (tuple2_inj h1).1 (pub_ne (by decide))

/-- Two unions of three tagged pairs are equal only with the same elements. -/
theorem u3_inj {a b c a' b' c' : Bytes}
    (h : add(add(⟪pub "1", a⟫, ⟪pub "2", b⟫), ⟪pub "3", c⟫) =
      add(add(⟪pub "1", a'⟫, ⟪pub "2", b'⟫), ⟪pub "3", c'⟫)) : a = a' ∧ b = b' ∧ c = c' := by
  rw [u3_eq, u3_eq] at h
  have hs := (node_inj h).2
  have hp : [⟪pub "1", a⟫, ⟪pub "2", b⟫, ⟪pub "3", c⟫].Perm [⟪pub "1", a'⟫, ⟪pub "2", b'⟫, ⟪pub "3", c'⟫] :=
    (List.mergeSort_perm _ ule).symm.trans (by rw [hs]; exact List.mergeSort_perm _ ule)
  have tag : ∀ {t : String} {v : Bytes}, ⟪pub t, v⟫ ∈ [⟪pub "1", a'⟫, ⟪pub "2", b'⟫, ⟪pub "3", c'⟫] →
      (t = "1" ∧ v = a') ∨ (t = "2" ∧ v = b') ∨ (t = "3" ∧ v = c') := by
    intro t v hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm <;> obtain ⟨ht, rfl⟩ := tuple2_inj hm <;> have ht' := pub_eq_pub.1 ht
    · exact .inl ⟨ht', rfl⟩
    · exact .inr (.inl ⟨ht', rfl⟩)
    · exact .inr (.inr ⟨ht', rfl⟩)
  have h1 := tag (hp.subset (show ⟪pub "1", a⟫ ∈ _ by simp))
  have h2 := tag (hp.subset (show ⟪pub "2", b⟫ ∈ _ by simp))
  have h3 := tag (hp.subset (show ⟪pub "3", c⟫ ∈ _ by simp))
  simp only [String.reduceEq, false_and, or_false, false_or, true_and] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- `mc` contained in (or equal to) a completed session's messages: its elements are among them. -/
theorem sub_elems {mc ks A B X Y : Bytes} (hm : ∀ e ∈ (unionArgsN "add") mc, ∀ xs, e ≠ node "add" xs)
    (h : (∃ rest, IsNormal sig rest ∧ add(mc, rest) = comm ks A B X Y) ∨ mc = comm ks A B X Y) :
    ∀ e ∈ (unionArgsN "add") mc, e ∈ elems ks A B X Y := by
  intro e he
  have hp := List.mergeSort_perm (elems ks A B X Y) ule
  rcases h with ⟨rest, -, h⟩ | rfl
  · rw [eu, comm_eq] at h
    exact hp.subset (mem_of_mkUnionN_eq hm h e he)
  · rw [comm_eq, unionArgsN_self] at he
    exact hp.subset he

theorem mem_elems {t : String} {v ks A B X Y : Bytes} (h : ⟪pub t, v⟫ ∈ elems ks A B X Y) :
    (t = "1" ∧ v = X) ∨ (t = "2" ∧ v = ⟪Y, macI ks A B X Y⟫) ∨ (t = "3" ∧ v = macR ks A B X Y) := by
  simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> obtain ⟨ht, rfl⟩ := tuple2_inj h <;> have ht' := pub_eq_pub.1 ht
  · exact .inl ⟨ht', rfl⟩
  · exact .inr (.inl ⟨ht', rfl⟩)
  · exact .inr (.inr ⟨ht', rfl⟩)

theorem mac_inj {k m k' m' : Bytes} (h : MAC(k, m) = MAC(k', m')) : k = k' ∧ m = m' := by
  rw [emac, emac] at h; simpa using (node_inj h).2

theorem first_inj {x y : Bytes} (h : first(x) = first(y)) : x = y := by
  rw [efirst, efirst] at h; simpa using (node_inj h).2

theorem macI_inj {ks A B X Y ks' A' B' X' Y' : Bytes} (h : macI ks A B X Y = macI ks' A' B' X' Y') :
    ks = ks' ∧ A = A' ∧ B = B' ∧ X = X' ∧ Y = Y' := by
  obtain ⟨h1, h2⟩ := mac_inj h
  obtain ⟨-, h3, h4, h5, h6⟩ := tuple5_inj h2
  exact ⟨first_inj h1, h3, h4, h5, h6⟩

theorem macI_ne_macR {ks A B X Y ks' A' B' X' Y' : Bytes} : macI ks A B X Y ≠ macR ks' A' B' X' Y' := by
  intro h
  obtain ⟨-, h2⟩ := mac_inj h
  exact pub_ne (by decide) (tuple5_inj h2).1

theorem comm_inj {ks A B X Y ks' A' B' X' Y' : Bytes} (h : comm ks A B X Y = comm ks' A' B' X' Y') :
    ks = ks' ∧ A = A' ∧ B = B' ∧ X = X' ∧ Y = Y' := by
  unfold comm at h
  obtain ⟨-, h2, -⟩ := u3_inj h
  exact macI_inj (tuple2_inj h2).2

/-! ## The lemma -/

/-- The conclusion of `CK_secure_UM3` for the session `⟪"UM3", A, B, cm⟫`. -/
def Concl (tr : ExecTrace) (A B cm : Bytes) : Prop :=
  (∃ k_t, ActionAt tr k_t (LAction.user (Action.SessionKeyReveal ⟪pub "UM3", A, B, cm⟫))) ∨
  (∃ k_t, ActionAt tr k_t (LAction.user (Action.Corrupt A)) ∧
      ¬∃ l, ActionAt tr l (LAction.user (Action.Expire ⟪pub "UM3", A, B, cm⟫)) ∧ l < k_t) ∨
  (∃ k_t, ActionAt tr k_t (LAction.user (Action.SessionStateReveal ⟪pub "UM3", A, B, cm⟫)) ∧
      ((∃ l, ActionAt tr l (LAction.user (Action.Corrupt A))) ∨ ∃ l, ActionAt tr l (LAction.user (Action.Corrupt B)))) ∨
  (∃ l ms matchingComm, IsNormal sig matchingComm ∧
      ActionAt tr l (LAction.user (Action.Sid ⟪pub "UM3", B, A, matchingComm⟫)) ∧
      ms = ⟪pub "UM3", B, A, matchingComm⟫ ∧
      ((∃ rest, IsNormal sig rest ∧ add(matchingComm, rest) = cm) ∨ matchingComm = cm) ∧
      (¬∃ v, ActionAt tr v (LAction.user (Action.SidUpdated ms))) ∧
      ((∃ k_t, ActionAt tr k_t (LAction.user (Action.SessionKeyReveal ms))) ∨
        (∃ k_t, ActionAt tr k_t (LAction.user (Action.Corrupt B)) ∧
          ¬∃ l_t, ActionAt tr l_t (LAction.user (Action.Expire ms)) ∧ l_t < k_t) ∨
        ∃ k_t, ActionAt tr k_t (LAction.user (Action.SessionStateReveal ms)) ∧
          ((∃ l_t, ActionAt tr l_t (LAction.user (Action.Corrupt A))) ∨
            ∃ l_t, ActionAt tr l_t (LAction.user (Action.Corrupt B))))) ∨
  ((¬∃ l matchingComm, IsNormal sig matchingComm ∧
      ActionAt tr l (LAction.user (Action.Sid ⟪pub "UM3", B, A, matchingComm⟫)) ∧
      ((∃ rest, IsNormal sig rest ∧ add(matchingComm, rest) = cm) ∨ matchingComm = cm) ∧
      ¬∃ v, ActionAt tr v (LAction.user (Action.SidUpdated ⟪pub "UM3", B, A, matchingComm⟫))) ∧
    ∃ k_t, ActionAt tr k_t (LAction.user (Action.Corrupt B)) ∧
      ¬∃ l, ActionAt tr l (LAction.user (Action.Expire ⟪pub "UM3", A, B, cm⟫)) ∧ l < k_t)

/-- An ephemeral exponent is not corrupt. -/
theorem eph_nc {trP : ProofTrace} {j : Nat} {e A : Bytes} (h : ephOk e A (trP.prefix j)) :
    ¬ (e.label trP).IsCorrupt trP.erase := fun hc => by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.2.1), h.2.2.1] at hc
  exact Label.not_isCorrupt_secret _ hc

theorem eph_usage {e A : Bytes} {tr : ProofTrace} (h : ephOk e A tr) : e.usage tr = ephUsage A := by
  rcases h.2.2.2 with hu | hp
  · exact hu
  · exfalso
    have := corrupt_of_canFlow hp
    rw [h.2.2.1] at this
    exact Label.not_isCorrupt_secret _ this

/-- An ephemeral exponent's usage names its session's actor. -/
theorem eph_actor {trP : ProofTrace} {p q : Nat} {e A A' : Bytes} (h : ephOk e A (trP.prefix p))
    (h' : ephOk e A' (trP.prefix q)) : A = A' := by
  have u1 := eph_usage h
  have u2 := eph_usage h'
  rw [Bytes.usage.mono _ _ _ (Trace.prefix_le trP p) (Bytes.wellFormed_of_invariant _ _ h.2.1)] at u1
  rw [Bytes.usage.mono _ _ _ (Trace.prefix_le trP q) (Bytes.wellFormed_of_invariant _ _ h'.2.1)] at u2
  rw [u1] at u2
  simpa [ephUsage] using u2

/-- The Diffie-Hellman value of two ephemeral exponents is not corrupt. -/
theorem hon_nc (hbd : BytesDisjoint) {trP : ProofTrace} {p q : Nat} {x y A A' : Bytes}
    (hx : ephOk x A (trP.prefix p)) (hy : ephOk y A' (trP.prefix q)) :
    ¬ ((((pub "g" ^ₜ y) ^ₜ x).label trP).IsCorrupt trP.erase) := fun hc => by
  rcases dh_corrupt hbd (view_of_fresh hbd hx.1) (view_of_fresh hbd hy.1) hc with h | h
  · exact eph_nc hx h
  · exact eph_nc hy h

/-- A `BeforeExpire(tid)`: a `SessionKeyReveal(tid)`, or `Corrupt` of the session's actor. -/
theorem reveal_cases {trP : ProofTrace} (hinv : trP.Invariant) {tid : Bytes} {i : Nat}
    (hi : ActionAt trP.erase i (LAction.user (Action.BeforeExpire tid))) :
    ActionAt trP.erase i (LAction.user (Action.SessionKeyReveal tid)) ∨
      ∃ A B c, tid = ⟪pub "UM3", A, B, c⟫ ∧ ActionAt trP.erase i (LAction.user (Action.Corrupt A)) := by
  obtain ⟨ri, hri, -, hS⟩ := act_inv hinv hi
  rcases hS with h | ⟨A, B, c, rfl, h⟩
  · exact .inl ⟨ri, hri, h⟩
  · exact .inr ⟨A, B, c, rfl, ri, hri, h⟩

/-- A reveal of the key of `s` (`BeforeExpire(s)`) is before the expiry of `s`, if any
    (`corrupt_and_reveal_not_too_early`). -/
theorem before_expire {tr : ExecTrace} (hres : Restrictions tr) {s : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.BeforeExpire s))) :
    ¬∃ l, ActionAt tr l (LAction.user (Action.Expire s)) ∧ l < i := by
  rintro ⟨l, hl, hli⟩
  have := hres.2.2.1.2 i l s ⟨hi, hl⟩
  omega

/-- The only `SidUpdated` identifiers are first identifiers, not completed ones. -/
theorem not_updated {trP : ProofTrace} (hinv : trP.Invariant) {A B ks A0 B0 X Y : Bytes} :
    ¬∃ v, ActionAt trP.erase v (LAction.user (Action.SidUpdated ⟪pub "UM3", A, B, comm ks A0 B0 X Y⟫)) := by
  rintro ⟨v, hv⟩
  obtain ⟨ri, hri, hmem, hS⟩ := act_inv hinv hv
  rcases hS with ⟨A', B', X', h⟩ | ⟨B', A', X', c, h⟩
  · exact comm_ne_pair (tuple4_inj h).2.2.2
  · exact comm_ne_u2 (tuple4_inj h).2.2.2

/-- A long-term key of an agent: corrupt only if the agent was corrupted. -/
theorem ltk_corrupted {trP : ProofTrace} {j : Nat} {l A : Bytes} (h : ltkOk l A (trP.prefix j))
    (hc : (l.label trP).IsCorrupt trP.erase) : ∃ c, ActionAt trP.erase c (LAction.user (Action.Corrupt A)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.2.1), h.2.2.1] at hc
  exact hc

/-- A long-term key corrupt on a prefix: its agent was corrupted before. -/
theorem ltk_corrupted_at {trP : ProofTrace} {j : Nat} {l A : Bytes} (h : ltkOk l A (trP.prefix j))
    (hc : (l.label (trP.prefix j)).IsCorrupt (trP.prefix j).erase) :
    ∃ c, c < j ∧ ActionAt trP.erase c (LAction.user (Action.Corrupt A)) := by
  rw [h.2.2.1] at hc
  obtain ⟨c, hc⟩ := hc
  rw [Trace.erase_prefix] at hc
  obtain ⟨hlt, hc⟩ := actionAt_prefix hc
  exact ⟨c, hlt, hc⟩

theorem lift_at {trP : ProofTrace} {j c : Nat} {a : LAction Action} (h : ActionAt (trP.prefix j).erase c a) :
    ActionAt trP.erase c a := actionAt_later (prefix_erase_le trP j) h

/-- A component of a known session key is corrupt, with its label on the whole trace. -/
theorem comp_corrupt {trP : ProofTrace} {k : Nat} {xs : List Bytes}
    (h2 : (node "second" [node "h" [tuple sig xs]]).Invariant (trP.prefix k))
    (hc : ((tuple sig xs).label (trP.prefix k)).IsCorrupt trP.erase) (d : Bytes) (hd : d ∈ xs) :
    (d.label trP).IsCorrupt trP.erase := by
  have h := tuple_corruptAC sig_knownAC rfl hc d hd
  have hi := tuple_args_InvariantAC sig_knownAC rfl (gen_args_Invariant (gen_args_Invariant h2)) d hd
  rwa [label_trP (Bytes.wellFormed_of_invariant _ _ hi)] at h

/-- The key's revealing session is the session itself. -/
theorem reveal_self {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase) {A B cm : Bytes}
    {i' : Nat} (hi' : ActionAt trP.erase i' (LAction.user (Action.BeforeExpire ⟪pub "UM3", A, B, cm⟫))) :
    Concl trP.erase A B cm := by
  rcases reveal_cases hinv hi' with hr | ⟨A', B', c, h, hc⟩
  · exact .inl ⟨i', hr⟩
  · obtain ⟨-, rfl, -, -⟩ := tuple4_inj h
    exact .inr (.inl ⟨i', hc, before_expire hres hi'⟩)

/-- The key's revealing session is a matching session. -/
theorem reveal_match {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase)
    {A B ks A0 B0 X Y : Bytes} {i' j' : Nat} (hcmN : IsNormal sig (comm ks A0 B0 X Y))
    (hS : ActionAt trP.erase j' (LAction.user (Action.Sid ⟪pub "UM3", B, A, comm ks A0 B0 X Y⟫)))
    (hi' : ActionAt trP.erase i' (LAction.user (Action.BeforeExpire ⟪pub "UM3", B, A, comm ks A0 B0 X Y⟫))) :
    Concl trP.erase A B (comm ks A0 B0 X Y) := by
  refine .inr (.inr (.inr (.inl ⟨j', _, _, hcmN, hS, rfl, .inr rfl, not_updated hinv, ?_⟩)))
  rcases reveal_cases hinv hi' with hr | ⟨A', B', c, h, hc⟩
  · exact .inl ⟨i', hr⟩
  · obtain ⟨-, rfl, -, -⟩ := tuple4_inj h
    exact .inr (.inl ⟨i', hc, before_expire hres hi'⟩)

/-- **A revealed session with the key of the session `⟪"UM3", A, B, cm⟫`** (of the initiator `A0` and the
    responder `B0`, with `kstring = h(x)`): it has the same identifier or the matching one, as the key
    gives the agents, the half-keys and the confirmations. -/
theorem reveal_case {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase)
    {A B A0 B0 X Y d1 d2 : Bytes} (hAB : (A = A0 ∧ B = B0) ∨ (A = B0 ∧ B = A0))
    (hcmN : IsNormal sig (comm h(⟪d1, d2, A0, B0, X, Y⟫) A0 B0 X Y))
    {tid : Bytes} {i' j' : Nat} (hi' : ActionAt trP.erase i' (LAction.user (Action.BeforeExpire tid)))
    (hj' : derived trP.erase j' tid (node "second" [node "h" [⟪d1, d2, A0, B0, X, Y⟫]])) :
    Concl trP.erase A B (comm h(⟪d1, d2, A0, B0, X, Y⟫) A0 B0 X Y) := by
  obtain ⟨role', hj'⟩ := hj'
  obtain ⟨ri, hri, -, -, hsid, hC⟩ := act_inv hinv hj'
  have hS : ActionAt trP.erase j' (LAction.user (Action.Sid tid)) := ⟨ri, hri, hsid⟩
  have hkey : ∀ {x : Bytes}, node "second" [node "h" [⟪d1, d2, A0, B0, X, Y⟫]] = second(h(x)) →
      h(x) = h(⟪d1, d2, A0, B0, X, Y⟫) ∧ x = ⟪d1, d2, A0, B0, X, Y⟫ := by
    intro x hx
    rw [key_node] at hx
    have h1 := (node_inj hx).2
    simp only [List.cons.injEq, and_true] at h1
    have h2 := (node_inj h1).2
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    exact ⟨rfl, rfl⟩
  have key : tid = ⟪pub "UM3", A0, B0, comm h(⟪d1, d2, A0, B0, X, Y⟫) A0 B0 X Y⟫ ∨
      tid = ⟪pub "UM3", B0, A0, comm h(⟪d1, d2, A0, B0, X, Y⟫) A0 B0 X Y⟫ := by
    rcases hC with ⟨-, A1, B1, ex1, ea1, eb1, Y1, rfl, -, -, -, -, -, -, -, hk1, -⟩ |
      ⟨-, B1, A1, ey1, ea1, eb1, X1, rfl, -, -, -, -, -, -, -, hk1, -⟩
    · unfold ksI at hk1
      obtain ⟨h1, h2⟩ := hkey hk1
      obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := tuple6_inj h2
      left
      unfold ksI
      rw [h1]
    · unfold ksR at hk1
      obtain ⟨h1, h2⟩ := hkey hk1
      obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := tuple6_inj h2
      right
      unfold ksR
      rw [h1]
  rcases key with rfl | rfl <;> rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact reveal_self hinv hres hi'
  · exact reveal_match hinv hres hcmN hS hi'
  · exact reveal_match hinv hres hcmN hS hi'
  · exact reveal_self hinv hres hi'

/-- An honest `Activate` with the confirmation `MAC(k, m)`: a responder's, whose half-key is in `m`. -/
theorem honest_act (hbd : BytesDisjoint) {trP : ProofTrace} (hinv : trP.Invariant) {q : Nat} {B A X Y k m : Bytes}
    (hq : ActionAt trP.erase q (LAction.user (Action.Activate
      ⟪pub "UM3", B, A, add(⟪pub "1", X⟫, ⟪pub "2", ⟪Y, MAC(k, m)⟫⟫)⟫))) :
    ∃ ks' A' B' X' ey', MAC(k, m) = macI ks' A' B' X' (pub "g" ^ₜ ey') ∧ ephOk ey' B' (trP.prefix q) := by
  obtain ⟨_, -, -, hA⟩ := act_inv hinv hq
  rcases hA with ⟨A3, B3, ex3, h3, he3⟩ | ⟨B3, A3, ey3, ea3, eb3, X3, h3, he3⟩
  · exact absurd (tuple4_inj h3).2.2.2 (u2_ne_gx hbd he3.1)
  · obtain ⟨-, h4⟩ := u2_inj (tuple4_inj h3).2.2.2
    exact ⟨_, A3, B3, X3, ey3, (tuple2_inj h4).2, he3⟩

/-- An honest initiator's `Complete` with the confirmation `MAC(k, m)` in its third message. -/
theorem honest_comp {trP : ProofTrace} (hinv : trP.Invariant) {q : Nat} {A B X Y c k m key : Bytes}
    (hq : ActionAt trP.erase q (LAction.user (Action.Complete
      ⟪pub "UM3", A, B, add(add(⟪pub "1", X⟫, ⟪pub "2", ⟪Y, c⟫⟫), ⟪pub "3", MAC(k, m)⟫)⟫ (pub "I") key))) :
    ∃ ks' A' B' ex' Y', MAC(k, m) = macR ks' A' B' (pub "g" ^ₜ ex') Y' ∧ ephOk ex' A' (trP.prefix q) := by
  obtain ⟨-, -, -, -, -, hC⟩ := act_inv hinv hq
  rcases hC with ⟨-, A3, B3, ex3, ea3, eb3, Y3, h3, he3, -⟩ | ⟨h, -⟩
  · have h4 := (tuple4_inj h3).2.2.2
    unfold comm at h4
    obtain ⟨-, -, h5⟩ := u3_inj h4
    exact ⟨_, A3, B3, ex3, Y3, h5, he3⟩
  · exact absurd h (pub_ne (by decide))

/-- **The confirmation received by a completion of the initiator's session `⟪"UM3", A, B, cm⟫`**, whose
    peer's half-key `Y` is not an honest one: not an honest session's, so `first(kstring)` was publishable,
    and a long-term key of `A` or `B` was corrupted before, or the key was revealed. -/
theorem mac_init (hbd : BytesDisjoint) {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase)
    {A B ks X Y : Bytes} (hY : ∀ ey p B', Y = pub "g" ^ₜ ey → ephOk ey B' (trP.prefix p) → False)
    {j0 : Nat} {role0 k0 : Bytes}
    (hj0 : ActionAt trP.erase j0 (LAction.user (Action.Complete ⟪pub "UM3", A, B, comm ks A B X Y⟫ role0 k0))) :
    Concl trP.erase A B (comm ks A B X Y) ∨ ∃ c, c < j0 ∧
      (ActionAt trP.erase c (LAction.user (Action.Corrupt A)) ∨ ActionAt trP.erase c (LAction.user (Action.Corrupt B))) := by
  obtain ⟨-, -, -, -, -, hC⟩ := act_inv hinv hj0
  rcases hC with ⟨-, A1, B1, ex1, ea1, eb1, Y1, hs, -, hla1, hlb1, -, -, -, -, -, hmac, hn1⟩ |
    ⟨-, B1, A1, ey1, ea1, eb1, X1, hs, he1, -, -, -, -, -, -, -, -, -⟩
  · obtain ⟨-, rfl, rfl, hc⟩ := tuple4_inj hs
    obtain ⟨rfl, -, -, rfl, rfl⟩ := comm_inj hc
    rcases hmac with (⟨q, B2, A2, X2, Y2, hq⟩ | ⟨q, A2, B2, X2, Y2, c2, key2, hq⟩) | hp
    · -- a responder's confirmation: `Y` is its half-key
      obtain ⟨ks', A', B', X', ey', hm, he'⟩ := honest_act hbd hinv (lift_at hq)
      obtain ⟨-, -, -, -, rfl⟩ := macI_inj hm
      exact (hY ey' q B' rfl he').elim
    · -- an initiator's confirmation has the tag `R`
      obtain ⟨ks', A', B', ex', Y', hm, -⟩ := honest_comp hinv (lift_at hq)
      exact (macI_ne_macR hm).elim
    · -- `first(kstring)` was publishable when the session completed
      have hc := corrupt_of_canFlow hp.2
      rw [efirst, gen_corrupt (.inl rfl), ksI, eh, hash_label] at hc
      simp only [Label.isCorrupt_join] at hc
      rcases hc with (hc | hc) | ⟨tid, i', j', hi', hj'⟩
      · exact (show False from hc).elim
      · have h' := tuple_corruptAC sig_knownAC rfl hc ((pub "g" ^ₜ eb1) ^ₜ ea1) (by simp)
        rcases dh_corrupt hbd (view_of_fresh hbd hla1.1) (view_of_fresh hbd hlb1.1) h' with h' | h'
        · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hla1 h'
          exact .inr ⟨c, hlt, .inl hc⟩
        · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hlb1 h'
          exact .inr ⟨c, hlt, .inr hc⟩
      · exact .inl (reveal_case hinv hres (.inl ⟨rfl, rfl⟩) hn1 (lift_at hi')
          (derived_later (prefix_erase_le trP j0) hj'))
  · obtain ⟨-, rfl, rfl, hc⟩ := tuple4_inj hs
    obtain ⟨-, -, -, -, rfl⟩ := comm_inj hc
    exact (hY ey1 j0 _ rfl he1).elim

/-- **The confirmation received by a completion of the responder's session `⟪"UM3", B, A, cm⟫`**, whose
    peer's half-key `X` is not an honest one (as `mac_init`). -/
theorem mac_resp (hbd : BytesDisjoint) {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase)
    {A B ks X Y : Bytes} (hX : ∀ ex p A', X = pub "g" ^ₜ ex → ephOk ex A' (trP.prefix p) → False)
    {j0 : Nat} {role0 k0 : Bytes}
    (hj0 : ActionAt trP.erase j0 (LAction.user (Action.Complete ⟪pub "UM3", B, A, comm ks A B X Y⟫ role0 k0))) :
    Concl trP.erase B A (comm ks A B X Y) ∨ ∃ c, c < j0 ∧
      (ActionAt trP.erase c (LAction.user (Action.Corrupt B)) ∨ ActionAt trP.erase c (LAction.user (Action.Corrupt A))) := by
  obtain ⟨-, -, -, -, -, hC⟩ := act_inv hinv hj0
  rcases hC with ⟨-, A1, B1, ex1, ea1, eb1, Y1, hs, he1, -⟩ |
    ⟨-, B1, A1, ey1, ea1, eb1, X1, hs, -, hla1, hlb1, -, -, -, -, -, hmac, hn1⟩
  · obtain ⟨-, rfl, rfl, hc⟩ := tuple4_inj hs
    obtain ⟨-, -, -, rfl, -⟩ := comm_inj hc
    exact (hX ex1 j0 _ rfl he1).elim
  · obtain ⟨-, rfl, rfl, hc⟩ := tuple4_inj hs
    obtain ⟨rfl, -, -, rfl, rfl⟩ := comm_inj hc
    rcases hmac with (⟨q, B2, A2, X2, Y2, hq⟩ | ⟨q, A2, B2, X2, Y2, c2, key2, hq⟩) | hp
    · -- a responder's confirmation has the tag `I`
      obtain ⟨ks', A', B', X', ey', hm, -⟩ := honest_act hbd hinv (lift_at hq)
      exact (macI_ne_macR hm.symm).elim
    · -- an initiator's confirmation: `X` is its half-key
      obtain ⟨ks', A', B', ex', Y', hm, he'⟩ := honest_comp hinv (lift_at hq)
      obtain ⟨-, h2⟩ := mac_inj hm
      obtain ⟨-, -, -, -, h5⟩ := tuple5_inj h2
      exact (hX ex' q A' h5 he').elim
    · -- `first(kstring)` was publishable when the session completed
      have hc := corrupt_of_canFlow hp.2
      rw [efirst, gen_corrupt (.inl rfl), ksR, eh, hash_label] at hc
      simp only [Label.isCorrupt_join] at hc
      rcases hc with (hc | hc) | ⟨tid, i', j', hi', hj'⟩
      · exact (show False from hc).elim
      · have h' := tuple_corruptAC sig_knownAC rfl hc ((pub "g" ^ₜ ea1) ^ₜ eb1) (by simp)
        rcases dh_corrupt hbd (view_of_fresh hbd hlb1.1) (view_of_fresh hbd hla1.1) h' with h' | h'
        · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hlb1 h'
          exact .inr ⟨c, hlt, .inl hc⟩
        · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hla1 h'
          exact .inr ⟨c, hlt, .inr hc⟩
      · exact .inl (reveal_case hinv hres (.inr ⟨rfl, rfl⟩) hn1 (lift_at hi')
          (derived_later (prefix_erase_le trP j0) hj'))

/-- **No matching session for an initiator's session `⟪"UM3", A, B, cm⟫`** whose peer's half-key `Y` is not
    an honest one, with `A ≠ B`: a responder's identifier has its own half-key as `Y`, an initiator's of `B`
    has a half-key other than `A`'s `X`, and an initiator's first identifier is not part of `cm`. -/
theorem nm_init (hbd : BytesDisjoint) {trP : ProofTrace} (hinv : trP.Invariant) {A B ks ex Y : Bytes} {p : Nat}
    (hAB : A ≠ B) (he : ephOk ex A (trP.prefix p))
    (hY : ∀ ey q B', Y = pub "g" ^ₜ ey → ephOk ey B' (trP.prefix q) → False) :
    ¬∃ l mc, IsNormal sig mc ∧ ActionAt trP.erase l (LAction.user (Action.Sid ⟪pub "UM3", B, A, mc⟫)) ∧
      ((∃ rest, IsNormal sig rest ∧ add(mc, rest) = comm ks A B (pub "g" ^ₜ ex) Y) ∨
        mc = comm ks A B (pub "g" ^ₜ ex) Y) ∧
      ¬∃ v, ActionAt trP.erase v (LAction.user (Action.SidUpdated ⟪pub "UM3", B, A, mc⟫)) := by
  rintro ⟨l, mc, -, hl, hsub, -⟩
  obtain ⟨_, -, -, hS⟩ := act_inv hinv hl
  rcases hS with ⟨A', B', ex', hs, he'⟩ | ⟨B', A', ey', ea', eb', X', hs, he'⟩ |
    ⟨k', A', B', ex', ea', eb', Y', hs, he', -⟩ | ⟨k', B', A', ey', ea', eb', X', hs, he', -⟩
  · -- an initiator's first identifier: its half-key is not an element of `cm`
    obtain ⟨-, -, -, rfl⟩ := tuple4_inj hs
    have hm := sub_elems (gx_nu hbd he'.1) hsub (pub "g" ^ₜ ex') (by rw [gx_flat hbd he'.1]; simp)
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> exact gx_ne_pair hbd he'.1 h
  · -- a responder's first identifier: its half-key is `Y`
    obtain ⟨-, -, -, rfl⟩ := tuple4_inj hs
    rcases mem_elems (sub_elems u2_nu hsub _ mem_u2) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · simp at h
    · exact hY ey' _ B' (tuple2_inj h).1.symm he'
    · simp at h
  · -- an initiator's completed identifier of `B`: its half-key `X` is `A`'s
    obtain ⟨-, rfl, -, rfl⟩ := tuple4_inj hs
    rcases mem_elems (sub_elems comm_nu hsub _ mem_comm1) with
      ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain rfl := gx_left hbd (view_of_fresh hbd he'.1) h
      exact hAB (eph_actor he he')
    · simp at h
    · simp at h
  · -- a responder's completed identifier: its half-key is `Y`
    obtain ⟨-, -, -, rfl⟩ := tuple4_inj hs
    rcases mem_elems (sub_elems comm_nu hsub _ mem_comm2) with
      ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · simp at h
    · exact hY ey' _ B' (tuple2_inj h).1.symm he'
    · simp at h

/-- **No matching session for a responder's session `⟪"UM3", B, A, cm⟫`** whose peer's half-key `X` is not
    an honest one, with `B ≠ A` (as `nm_init`). -/
theorem nm_resp (hbd : BytesDisjoint) {trP : ProofTrace} (hinv : trP.Invariant) {A B ks X ey : Bytes} {p : Nat}
    (hAB : B ≠ A) (he : ephOk ey B (trP.prefix p))
    (hX : ∀ ex q A', X = pub "g" ^ₜ ex → ephOk ex A' (trP.prefix q) → False) :
    ¬∃ l mc, IsNormal sig mc ∧ ActionAt trP.erase l (LAction.user (Action.Sid ⟪pub "UM3", A, B, mc⟫)) ∧
      ((∃ rest, IsNormal sig rest ∧ add(mc, rest) = comm ks A B X (pub "g" ^ₜ ey)) ∨
        mc = comm ks A B X (pub "g" ^ₜ ey)) ∧
      ¬∃ v, ActionAt trP.erase v (LAction.user (Action.SidUpdated ⟪pub "UM3", A, B, mc⟫)) := by
  rintro ⟨l, mc, -, hl, hsub, -⟩
  obtain ⟨_, -, -, hS⟩ := act_inv hinv hl
  rcases hS with ⟨A', B', ex', hs, he'⟩ | ⟨B', A', ey', ea', eb', X', hs, he'⟩ |
    ⟨k', A', B', ex', ea', eb', Y', hs, he', -⟩ | ⟨k', B', A', ey', ea', eb', X', hs, he', -⟩
  · obtain ⟨-, -, -, rfl⟩ := tuple4_inj hs
    have hm := sub_elems (gx_nu hbd he'.1) hsub (pub "g" ^ₜ ex') (by rw [gx_flat hbd he'.1]; simp)
    simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> exact gx_ne_pair hbd he'.1 h
  · -- a responder's first identifier of `A`: its half-key is `B`'s `Y`
    obtain ⟨-, rfl, -, rfl⟩ := tuple4_inj hs
    rcases mem_elems (sub_elems u2_nu hsub _ mem_u2) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · simp at h
    · obtain rfl := gx_left hbd (view_of_fresh hbd he'.1) (tuple2_inj h).1
      exact hAB (eph_actor he he')
    · simp at h
  · -- an initiator's completed identifier: its half-key is `X`
    obtain ⟨-, -, -, rfl⟩ := tuple4_inj hs
    rcases mem_elems (sub_elems comm_nu hsub _ mem_comm1) with
      ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact hX ex' _ A' h.symm he'
    · simp at h
    · simp at h
  · -- a responder's completed identifier of `A`: its half-key is `B`'s `Y`
    obtain ⟨-, rfl, -, rfl⟩ := tuple4_inj hs
    rcases mem_elems (sub_elems comm_nu hsub _ mem_comm2) with
      ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · simp at h
    · obtain rfl := gx_left hbd (view_of_fresh hbd he'.1) (tuple2_inj h).1
      exact hAB (eph_actor he he')
    · simp at h

/-- A least number with a property. -/
theorem exists_min {P : Nat → Prop} : ∀ n, P n → ∃ m, P m ∧ ∀ k, P k → m ≤ k
  | n, hn => by
    by_cases hm : ∃ k, P k ∧ k < n
    · obtain ⟨k, hk, hlt⟩ := hm
      exact exists_min k hk
    · exact ⟨n, hn, fun k hk => Nat.le_of_not_lt (fun hlt => hm ⟨k, hk, hlt⟩)⟩
termination_by n => n

/-- A corruption before every expiry of `s` (the first expiry follows a completion of `s`). -/
theorem early_of {trP : ProofTrace} (hinv : trP.Invariant) {s : Bytes} {P : Prop} {Q : Nat → Prop}
    (hc : ∀ j0 role0 k0, ActionAt trP.erase j0 (LAction.user (Action.Complete s role0 k0)) →
      P ∨ ∃ c, c < j0 ∧ Q c)
    (hn : ¬ (∃ l, ActionAt trP.erase l (LAction.user (Action.Expire s))) → P ∨ ∃ c, Q c) :
    P ∨ ∃ c, Q c ∧ ¬∃ l, ActionAt trP.erase l (LAction.user (Action.Expire s)) ∧ l < c := by
  by_cases hE : ∃ l, ActionAt trP.erase l (LAction.user (Action.Expire s))
  · obtain ⟨l1, hl1⟩ := hE
    obtain ⟨l0, hl0, hmin⟩ := exists_min (P := fun l => ActionAt trP.erase l (LAction.user (Action.Expire s))) l1 hl1
    obtain ⟨_, -, -, j0, role0, k0, hj0⟩ := act_inv hinv hl0
    rw [Trace.erase_prefix] at hj0
    obtain ⟨hj0l, hj0⟩ := actionAt_prefix hj0
    rcases hc j0 role0 k0 hj0 with hP | ⟨c, hc0, hq⟩
    · exact .inl hP
    · refine .inr ⟨c, hq, ?_⟩
      rintro ⟨l, hl, hlc⟩
      have := hmin l hl
      omega
  · rcases hn hE with hP | ⟨c, hq⟩
    · exact .inl hP
    · exact .inr ⟨c, hq, fun ⟨l, hl, _⟩ => hE ⟨l, hl⟩⟩

/-- **`CK_secure_UM3`**, proven with Bob DyLean's methodology: a known session key was revealed by the
    session or a matching one, or the components of its `kstring` are corrupt; then the peer's half-key
    is not an honest one, there is no matching session, and a long-term key of the actor or the peer
    was corrupted before the session completed. -/
theorem CK_secure_UM3_proof : CK_secure_UM3 := by
  have hbd : BytesDisjoint := bytes_disjoint
  rintro tr h _ hres i j role A B k s cm ⟨⟨hi, hK⟩, rfl⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  obtain ⟨-, -, -, -, -, hC⟩ := act_inv hinv hi
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  -- the printed statement nests its disjunctions to the left: from the original's (`Concl`)
  suffices hC' : Concl trP.erase A B cm by
    rcases hC' with h1 | h2 | h3 | ⟨l, ms, mc, hmc, hsid, hms, hd, hsu, hr⟩ | ⟨hn, k1, hk1, hex⟩
    · exact .inl (.inl (.inl (.inl h1)))
    · exact .inl (.inl (.inl (.inr h2)))
    · exact .inl (.inl (.inr h3))
    · refine .inl (.inr ⟨l, ms, mc, hmc, ⟨⟨⟨hsid, hms⟩, hd⟩, hsu⟩, ?_⟩)
      rcases hr with r1 | r2 | r3
      · exact .inl (.inl r1)
      · exact .inl (.inr r2)
      · exact .inr r3
    · exact .inr ⟨fun ⟨l, mc, hmc, ⟨hsid, hd⟩, hsu⟩ => hn ⟨l, mc, hmc, hsid, hd, hsu⟩, k1, hk1, hex⟩
  rcases hC with ⟨-, A1, B1, ex, ea, eb, Y, hs, he, hla, hlb, -, -, -, -, rfl, -, hn⟩ |
    ⟨-, B1, A1, ey, ea, eb, X, hs, he, hla, hlb, -, -, -, -, rfl, -, hn⟩
  · -- an initiator's session
    obtain ⟨-, rfl, rfl, rfl⟩ := tuple4_inj hs
    have hk2' := hk2
    rw [esecond, ksI, eh] at hk2'
    rw [esecond, gen_corrupt (.inr rfl), ksI, eh, hash_label] at hc
    simp only [Label.isCorrupt_join] at hc
    rcases hc with (hc | hc) | ⟨tid, i', j', hi', hj'⟩
    · exact (show False from hc).elim
    · -- the components are corrupt: `Y` is not an honest half-key
      have hYx := comp_corrupt hk2' hc (Y ^ₜ ex) (by simp)
      have hst := comp_corrupt hk2' hc ((pub "g" ^ₜ eb) ^ₜ ea) (by simp)
      have hY : ∀ ey p B', Y = pub "g" ^ₜ ey → ephOk ey B' (trP.prefix p) → False := by
        rintro ey p B' rfl he'
        exact hon_nc hbd he he' hYx
      have hcor := early_of hinv (s := ⟪pub "UM3", A, B, comm (ksI Y ex eb ea A B) A B (pub "g" ^ₜ ex) Y⟫)
        (P := Concl trP.erase A B (comm (ksI Y ex eb ea A B) A B (pub "g" ^ₜ ex) Y))
        (Q := fun c => ActionAt trP.erase c (LAction.user (Action.Corrupt A)) ∨
          ActionAt trP.erase c (LAction.user (Action.Corrupt B)))
        (fun j0 role0 k0 hj0 => mac_init hbd hinv hres hY hj0) (fun _ => by
          rcases dh_corrupt hbd (view_of_fresh hbd hla.1) (view_of_fresh hbd hlb.1) hst with h' | h'
          · obtain ⟨c, hc⟩ := ltk_corrupted hla h'; exact .inr ⟨c, .inl hc⟩
          · obtain ⟨c, hc⟩ := ltk_corrupted hlb h'; exact .inr ⟨c, .inr hc⟩)
      rcases hcor with hC | ⟨c, hcA | hcB, hce⟩
      · exact hC
      · exact .inr (.inl ⟨c, hcA, hce⟩)
      · by_cases hAB : A = B
        · subst hAB; exact .inr (.inl ⟨c, hcB, hce⟩)
        · exact .inr (.inr (.inr (.inr ⟨nm_init hbd hinv hAB he hY, c, hcB, hce⟩)))
    · exact reveal_case hinv hres (.inl ⟨rfl, rfl⟩) hn hi' hj'
  · -- a responder's session: its actor `A` is the responder, `B` the initiator
    obtain ⟨-, rfl, rfl, rfl⟩ := tuple4_inj hs
    have hk2' := hk2
    rw [esecond, ksR, eh] at hk2'
    rw [esecond, gen_corrupt (.inr rfl), ksR, eh, hash_label] at hc
    simp only [Label.isCorrupt_join] at hc
    rcases hc with (hc | hc) | ⟨tid, i', j', hi', hj'⟩
    · exact (show False from hc).elim
    · -- the components are corrupt: `X` is not an honest half-key
      have hXy := comp_corrupt hk2' hc (X ^ₜ ey) (by simp)
      have hst := comp_corrupt hk2' hc ((pub "g" ^ₜ ea) ^ₜ eb) (by simp)
      have hX : ∀ ex p A', X = pub "g" ^ₜ ex → ephOk ex A' (trP.prefix p) → False := by
        rintro ex p A' rfl he'
        exact hon_nc hbd he he' hXy
      have hcor := early_of hinv (s := ⟪pub "UM3", A, B, comm (ksR X ey ea eb B A) B A X (pub "g" ^ₜ ey)⟫)
        (P := Concl trP.erase A B (comm (ksR X ey ea eb B A) B A X (pub "g" ^ₜ ey)))
        (Q := fun c => ActionAt trP.erase c (LAction.user (Action.Corrupt A)) ∨
          ActionAt trP.erase c (LAction.user (Action.Corrupt B)))
        (fun j0 role0 k0 hj0 => mac_resp hbd hinv hres hX hj0) (fun _ => by
          rcases dh_corrupt hbd (view_of_fresh hbd hlb.1) (view_of_fresh hbd hla.1) hst with h' | h'
          · obtain ⟨c, hc⟩ := ltk_corrupted hlb h'; exact .inr ⟨c, .inl hc⟩
          · obtain ⟨c, hc⟩ := ltk_corrupted hla h'; exact .inr ⟨c, .inr hc⟩)
      rcases hcor with hC | ⟨c, hcA | hcB, hce⟩
      · exact hC
      · exact .inr (.inl ⟨c, hcA, hce⟩)
      · by_cases hAB : A = B
        · subst hAB; exact .inr (.inl ⟨c, hcB, hce⟩)
        · exact .inr (.inr (.inr (.inr ⟨nm_resp hbd hinv hAB he hX, c, hcB, hce⟩)))
    · exact reveal_case hinv hres (.inr ⟨rfl, rfl⟩) hn hi' hj'

end UM_three_pass

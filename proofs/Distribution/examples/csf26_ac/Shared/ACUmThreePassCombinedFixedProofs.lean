/-
  Design document §14 item 38 (D204, D205): `CK_secure_UM3` and `CK_secure` of
  `examples/csf26-ac/multiset-UD/dh/UM_three_pass_combined_fixed.spthy` (and its identical copy in `fast/`),
  the copy whose multiset union is the user-defined AC symbol `add`, with Bob DyLean's labels: the proof of
  `Distribution/examples/ake/dh/UM_three_pass_combined_fixed/Proofs.lean` ported as `Distribution/examples/csf26_ac/Shared/ACUmThreePassProofs.lean`
  (`KnownEqsAC`, the `_ac` proof setup, the original rules' `let`s written out, the printed statements'
  left-nested disjunctions). The original's description follows.
-/
/-
  Design document §16 (D95): the lemmas `CK_secure` and `CK_secure_UM3` of
  `examples/ake/dh/UM_three_pass_combined_fixed.spthy` (the one-pass and the three-pass Unified Model
  in one theory, with the protocol's name in the hashed values), proven with Bob DyLean's methodology,
  without hypotheses. The proof of `CK_secure_UM3` is that of `UM_three_pass`
  (`Distribution/examples/ake/dh/UM_three_pass/Proofs.lean`), with the one-pass sessions' keys in the labels; that of
  `CK_secure` is that of `UM_one_pass_fix` (`Distribution/examples/ake/dh/UM_one_pass_fix/Proofs.lean`).

  The labels: a long-term key of `A` is corrupt once `Corrupt(A)` is logged; ephemeral exponents are
  never corrupt (the session-state reveals never fire); their usage names the session's actor. The
  hash of a session key (`h(x)` of a one-pass session, `second(h(x))` of a three-pass one) is also
  corrupt once a session that derived the key revealed it: `SessionKeyReveal` or `Corrupt` of the
  session's actor, with `BeforeExpire`, at one position. (The identifier of a one-pass session
  `⟨A, B, X⟩` can be that of a three-pass session, `⟨'UM3', A', B', c⟩`, so a reveal names the actor.)

  `CK_secure_UM3`: as for `UM_three_pass`. `CK_secure`: a known key of a one-pass session has a corrupt
  Diffie-Hellman component, which needs a corrupt long-term key, or was revealed by a session that
  derived it, which is the session itself or its partner (the hashed values give the agents and the
  half-key). The expiries in the lemma are the three-pass sessions' (`Expire`), which never expire a
  one-pass session `⟨A, B, g^x⟩` of an initiator.
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import Distribution.examples.csf26_ac.Shared.ACUmThreePassCombinedFixed
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace UM_three_pass_combined_fixed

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

/-- The session `tid` of the actor `A` derived the key `k`, at `j`: a three-pass session
    `⟪"UM3", A, B, c⟫` or a one-pass session `⟪A, B, X⟫`. -/
def derivedBy (tr : ExecTrace) (j : Nat) (tid A k : Bytes) : Prop :=
  ((∃ role, ActionAt tr j (LAction.user (Action.Complete tid role k))) ∧ ∃ B c, tid = ⟪pub "UM3", A, B, c⟫) ∨
  ((∃ role, ActionAt tr j (LAction.user (Action.UM1_Complete tid role k))) ∧ ∃ B X, tid = ⟪A, B, X⟫)

theorem derivedBy_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {j : Nat} {tid A k : Bytes}
    (h : derivedBy tr1 j tid A k) : derivedBy tr2 j tid A k := by
  rcases h with ⟨⟨r, h⟩, hs⟩ | ⟨⟨r, h⟩, hs⟩
  · exact .inl ⟨⟨r, actionAt_later hle h⟩, hs⟩
  · exact .inr ⟨⟨r, actionAt_later hle h⟩, hs⟩

/-- Corrupt once a session of `A` that derived the key `k` revealed it: `SessionKeyReveal` or `Corrupt(A)`,
    with `BeforeExpire`, at one position. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid A i j, derivedBy tr j tid A k ∧ ActionAt tr i (LAction.user (Action.BeforeExpire tid)) ∧
    (ActionAt tr i (LAction.user (Action.SessionKeyReveal tid)) ∨ ActionAt tr i (LAction.user (Action.Corrupt A)))
  isCorrupt_mono _ _ hle := fun ⟨tid, A, i, j, hd, hi, hr⟩ =>
    ⟨tid, A, i, j, derivedBy_later hle hd, actionAt_later hle hi, hr.imp (actionAt_later hle) (actionAt_later hle)⟩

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
  hashLabel x := (revLabel (node "h" [x])).join (revLabel (node "second" [node "h" [x]]))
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
  h(⟪Y ^ₜ ex, (pub "g" ^ₜ eb) ^ₜ ea, A, B, pub "g" ^ₜ ex, Y, pub "UM3"⟫)

/-- The responder's `kstring`. -/
def ksR (X ey ea eb A B : Bytes) : Bytes :=
  h(⟪X ^ₜ ey, (pub "g" ^ₜ ea) ^ₜ eb, A, B, X, pub "g" ^ₜ ey, pub "UM3"⟫)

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

/-- A one-pass initiator's session `sid = ⟪A, B, g^ex⟫` derived `k`. -/
def accI1 (sid k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ A B ex ea eb, sid = ⟪A, B, pub "g" ^ₜ ex⟫ ∧ ephOk ex A tr ∧ ltkOk ea A tr ∧ ltkOk eb B tr ∧
    k = h(⟪(pub "g" ^ₜ eb) ^ₜ ex, (pub "g" ^ₜ eb) ^ₜ ea, A, B, pub "g" ^ₜ ex, pub "g" ^ₜ eb, pub "UM1"⟫)

/-- A one-pass responder's session `sid = ⟪B, A, X⟫` derived `k`. -/
def accR1 (sid k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ B A X ea eb, sid = ⟪B, A, X⟫ ∧ IsNormal sig X ∧ X.Publishable tr ∧ ltkOk ea A tr ∧ ltkOk eb B tr ∧
    k = h(⟪X ^ₜ eb, (pub "g" ^ₜ ea) ^ₜ eb, A, B, X, pub "g" ^ₜ eb, pub "UM1"⟫)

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
  MAC(first(h(⟪σ.Y ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y, pub "UM3"⟫)),
    ⟪pub "I", σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y⟫)
@[simp] def I_Complete.conf (σ : I_Complete.Vars) (_ : Vector Bytes I_Complete.nFresh) : Bytes :=
  MAC(first(h(⟪σ.Y ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y, pub "UM3"⟫)),
    ⟪pub "R", σ.B, σ.A, σ.Y, pub "g" ^ₜ σ.ex⟫)
@[simp] def I_Complete.key (σ : I_Complete.Vars) (_ : Vector Bytes I_Complete.nFresh) : Bytes :=
  second(h(⟪σ.Y ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y, pub "UM3"⟫))
@[simp] def I_Complete.sid (σ : I_Complete.Vars) (fr : Vector Bytes I_Complete.nFresh) : Bytes :=
  ⟪pub "UM3", σ.A, σ.B, add(add(⟪pub "1", pub "g" ^ₜ σ.ex⟫, ⟪pub "2", σ.Y, I_Complete.confB σ fr⟫),
    ⟪pub "3", I_Complete.conf σ fr⟫)⟫
@[simp] def R_Activate.conf (σ : R_Activate.Vars) (fr : Vector Bytes R_Activate.nFresh) : Bytes :=
  MAC(first(h(⟪σ.X ^ₜ R_Activate.ey fr, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ R_Activate.ey fr, pub "UM3"⟫)),
    ⟪pub "I", σ.A, σ.B, σ.X, pub "g" ^ₜ R_Activate.ey fr⟫)
@[simp] def R_Activate.sid (σ : R_Activate.Vars) (fr : Vector Bytes R_Activate.nFresh) : Bytes :=
  ⟪pub "UM3", σ.B, σ.A, add(⟪pub "1", σ.X⟫, ⟪pub "2", pub "g" ^ₜ R_Activate.ey fr, R_Activate.conf σ fr⟫)⟫
@[simp] def R_Complete.confA (σ : R_Complete.Vars) (_ : Vector Bytes R_Complete.nFresh) : Bytes :=
  MAC(first(h(⟪σ.X ^ₜ σ.ey, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.ey, pub "UM3"⟫)),
    ⟪pub "R", σ.B, σ.A, pub "g" ^ₜ σ.ey, σ.X⟫)
@[simp] def R_Complete.confB (σ : R_Complete.Vars) (_ : Vector Bytes R_Complete.nFresh) : Bytes :=
  MAC(first(h(⟪σ.X ^ₜ σ.ey, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.ey, pub "UM3"⟫)),
    ⟪pub "I", σ.A, σ.B, σ.X, pub "g" ^ₜ σ.ey⟫)
@[simp] def R_Complete.key (σ : R_Complete.Vars) (_ : Vector Bytes R_Complete.nFresh) : Bytes :=
  second(h(⟪σ.X ^ₜ σ.ey, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.ey, pub "UM3"⟫))
@[simp] def R_Complete.sid (σ : R_Complete.Vars) (fr : Vector Bytes R_Complete.nFresh) : Bytes :=
  ⟪pub "UM3", σ.B, σ.A, add(add(⟪pub "1", σ.X⟫, ⟪pub "2", pub "g" ^ₜ σ.ey, R_Complete.confB σ fr⟫),
    ⟪pub "3", R_Complete.confA σ fr⟫)⟫

@[simp] def UM1_I_Complete.sid (σ : UM1_I_Complete.Vars) (_ : Vector Bytes UM1_I_Complete.nFresh) : Bytes :=
  ⟪σ.A, σ.B, pub "g" ^ₜ σ.ex⟫
@[simp] def UM1_I_Complete.k (σ : UM1_I_Complete.Vars) (_ : Vector Bytes UM1_I_Complete.nFresh) : Bytes :=
  h(⟪(pub "g" ^ₜ σ.eb) ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, pub "g" ^ₜ σ.eb, pub "UM1"⟫)
@[simp] def UM1_R_Complete.sid (σ : UM1_R_Complete.Vars) (_ : Vector Bytes UM1_R_Complete.nFresh) : Bytes :=
  ⟪σ.B, σ.A, σ.X⟫
@[simp] def UM1_R_Complete.k (σ : UM1_R_Complete.Vars) (_ : Vector Bytes UM1_R_Complete.nFresh) : Bytes :=
  h(⟪σ.X ^ₜ σ.eb, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.eb, pub "UM1"⟫)

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => ltkOk l A tr
    | .Pk A p => ∃ l, p = pub "g" ^ₜ l ∧ ltkOk l A tr
    | .I_Act ex A _ => ephOk ex A tr
    | .SessionState _ A _ => isPub A = true
    | .SessionKey sid A k => k.Invariant tr ∧ (∃ x, k = node "second" [node "h" [x]] ∨ k = node "h" [x]) ∧
        ∃ j, derivedBy tr.erase j sid A k
    | .I_Comp sid => ∃ j role k, ActionAt tr.erase j (LAction.user (Action.Complete sid role k))
    | .R_Act ey B _ X => ephOk ey B tr ∧ IsNormal sig X ∧ X.Publishable tr
    | .R_Comp sid => ∃ j role k, ActionAt tr.erase j (LAction.user (Action.Complete sid role k))
    | .UM1_I_Act ex A _ => ephOk ex A tr
    | .UM1_I_Comp _ => True
    | .UM1_R_Comp _ => True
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
      obtain ⟨hk, hx, ⟨j, hj⟩⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, ⟨j, derivedBy_later he hj⟩⟩
    | I_Comp sid => obtain ⟨j, r, k, h⟩ := h; exact ⟨j, r, k, actionAt_later he h⟩
    | R_Act ey B _ X => exact ⟨liftE h.1, h.2.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.2⟩
    | R_Comp sid => obtain ⟨j, r, k, h⟩ := h; exact ⟨j, r, k, actionAt_later he h⟩
    | UM1_I_Act ex A _ => exact liftE h
    | UM1_I_Comp _ => trivial
    | UM1_R_Comp _ => trivial

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Complete sid role k => k.Invariant tr ∧ LAction.user (Action.Sid sid) ∈ acts ∧
        ((role = pub "I" ∧ accI sid k tr) ∨ (role = pub "R" ∧ accR sid k tr))
    | .Activate sid => actI sid tr ∨ actR sid tr
    | .Sid sid => actI sid tr ∨ actR sid tr ∨ (∃ k, accI sid k tr) ∨ (∃ k, accR sid k tr)
    | .SidUpdated sid => (∃ A B X, sid = ⟪pub "UM3", A, B, ⟪pub "1", X⟫⟫) ∨
        (∃ B A X c, sid = ⟪pub "UM3", B, A, add(⟪pub "1", X⟫, ⟪pub "2", c⟫)⟫)
    | .Expire sid => ∃ j role k, ActionAt tr.erase j (LAction.user (Action.Complete sid role k))
    | .UM1_Complete sid role k => k.Invariant tr ∧ ((role = pub "I" ∧ accI1 sid k tr) ∨ (role = pub "R" ∧ accR1 sid k tr))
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
      ((revLabel (node "h" [x])).join (revLabel (node "second" [node "h" [x]]))) := by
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

theorem nT7 {a b c d e f g : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) (hc : IsNormal sig c)
    (hd : IsNormal sig d) (he : IsNormal sig e) (hf : IsNormal sig f) (hg : IsNormal sig g) :
    IsNormal sig ⟪a, b, c, d, e, f, g⟫ :=
  nTupC ha (nT6 hb hc hd he hf hg)

theorem nKsI {Y ex eb ea A B : Bytes} (hY : IsNormal sig Y) (hex : IsNormal sig ex) (heb : IsNormal sig eb)
    (hea : IsNormal sig ea) (hA : IsNormal sig A) (hB : IsNormal sig B) : IsNormal sig (ksI Y ex eb ea A B) :=
  nH (nT7 (nExp hY hex) (nExp (nG heb) hea) hA hB (nG hex) hY (nPub _))

theorem nKsR {X ey ea eb A B : Bytes} (hX : IsNormal sig X) (hey : IsNormal sig ey) (hea : IsNormal sig ea)
    (heb : IsNormal sig eb) (hA : IsNormal sig A) (hB : IsNormal sig B) : IsNormal sig (ksR X ey ea eb A B) :=
  nH (nT7 (nExp hX hey) (nExp (nG hea) heb) hA hB hX (nG hey) (nPub _))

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
  have hxI : ⟪σ.Y ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, σ.Y, pub "UM3"⟫.Invariant tr :=
    tuple_InvariantAC sig_knownAC rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant hY.1 he.2.1, dhOf_Invariant hgb.1 hla.2.1, (isPub_publishable hA tr).1,
        (isPub_publishable hB tr).1, hgx.1, hY.1, (pub_publishable _ _).1⟩)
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
    · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, .inl (key_node _)⟩, ⟨tr.length, .inl ⟨⟨_, hj⟩, σ.B, _, rfl⟩⟩⟩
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
    have hxR : ⟪σ.X ^ₜ fr[0], (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ fr[0], pub "UM3"⟫.Invariant tr' :=
      tuple_InvariantAC sig_knownAC rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨dhOf_Invariant hX'.1 he'.2.1, dhOf_Invariant hga.1 (lift3 hle hlb.2).1, (isPub_publishable hA tr').1,
          (isPub_publishable hB tr').1, hX'.1, hgy.1, (pub_publishable _ _).1⟩)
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
  have hxR : ⟪σ.X ^ₜ σ.ey, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.ey, pub "UM3"⟫.Invariant tr :=
    tuple_InvariantAC sig_knownAC rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant hX.1 he.2.1, dhOf_Invariant hga.1 hlb.2.1, (isPub_publishable hA tr).1,
        (isPub_publishable hB tr).1, hX.1, hgy.1, (pub_publishable _ _).1⟩)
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
  · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, .inl (key_node _)⟩, ⟨tr.length, .inl ⟨⟨_, hj⟩, σ.A, _, rfl⟩⟩⟩⟩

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

/-- A revealed session key: its label is corrupt once the reveal is logged. -/
theorem key_reveal {tr tr' : ProofTrace} (hle : tr ≤ tr') {sid A k : Bytes} {i : Nat}
    (h : FactInv.inv (Fact.SessionKey sid A k) tr)
    (hi : ActionAt tr'.erase i (LAction.user (Action.BeforeExpire sid)))
    (hr : ActionAt tr'.erase i (LAction.user (Action.SessionKeyReveal sid)) ∨
      ActionAt tr'.erase i (LAction.user (Action.Corrupt A))) : k.Publishable tr' := by
  obtain ⟨hk, ⟨x, hkx⟩, ⟨j, hj⟩⟩ := h
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  have he := Trace.erase.mono tr tr' hle
  intro trL hleL _
  have hrev : (revLabel k).IsCorrupt trL :=
    ⟨sid, A, i, j, derivedBy_later hleL (derivedBy_later he hj), actionAt_later hleL hi,
      hr.imp (actionAt_later hleL) (actionAt_later hleL)⟩
  rcases hkx with rfl | rfl
  · rw [gen_corrupt (.inr rfl), hash_label]
    simp only [Label.isCorrupt_join]
    exact .inr (.inr hrev)
  · rw [hash_label]
    simp only [Label.isCorrupt_join]
    exact .inr (.inl hrev)

theorem csk_ok : RuleInv Corrupt_SessionKey (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SessionKey σ.sid σ.A σ.k))) (by simp [Corrupt_SessionKey])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, Corrupt_SessionKey, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Corrupt_SessionKey], ?_⟩
  intro m hm
  simp only [Corrupt_SessionKey, List.mem_singleton] at hm
  subst hm
  obtain ⟨i, hl⟩ := hlog
  exact key_reveal hle h (actionAt_of_loggedAt hl (a := Action.BeforeExpire σ.sid) (by simp [Corrupt_SessionKey]))
    (.inr (actionAt_of_loggedAt hl (a := Action.Corrupt σ.A) (by simp [Corrupt_SessionKey])))⟩

theorem rsk_ok : RuleInv Reveal_SessionKey (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SessionKey σ.sid σ.A σ.k))) (by simp [Reveal_SessionKey])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, Reveal_SessionKey, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_SessionKey], ?_⟩
  intro m hm
  simp only [Reveal_SessionKey, List.mem_singleton] at hm
  subst hm
  obtain ⟨i, hl⟩ := hlog
  exact key_reveal hle h (actionAt_of_loggedAt hl (a := Action.BeforeExpire σ.sid) (by simp [Reveal_SessionKey]))
    (.inl (actionAt_of_loggedAt hl (a := Action.SessionKeyReveal σ.sid) (by simp [Reveal_SessionKey])))⟩

/-! ### The one-pass rules -/

theorem um1iact_ok :
    RuleInvF UM1_I_Activate (fun σ _ => (fun _ => Label.secret, ephUsage σ.A)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ _
  simp only [UM1_I_Activate] at hwf
  have h0 := hfr 0 (by decide)
  have p0 := hpos 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, UM1_I_Activate, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have he' : ephOk fr[0] σ.A tr' := ⟨p0.1, lift3 hle h0⟩
  refine ⟨?_, by simp [UM1_I_Activate]⟩
  intro c hc
  simp only [UM1_I_Activate, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact he'
  · exact hwf.1⟩

theorem um1icomp_ok (hbd : BytesDisjoint) : RuleInvF UM1_I_Complete (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  simp only [UM1_I_Complete] at hwf
  obtain ⟨hexf, hA, hB, heaf, hebf⟩ := hwf
  simp only [UM1_I_Complete, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, FactInv.inv] at hprems
  obtain ⟨he, hla, l, hpl, hlb⟩ := hprems
  obtain rfl := gx_left hbd (view_of_fresh hbd hebf) hpl
  have hgb := gx_publishable hbd hlb.2 ltk_ne
  have hgx := gx_publishable hbd he.2 eph_ne
  have hx : ⟪(pub "g" ^ₜ σ.eb) ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, pub "g" ^ₜ σ.eb,
      pub "UM1"⟫.Invariant tr :=
    tuple_InvariantAC sig_knownAC rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant hgb.1 he.2.1, dhOf_Invariant hgb.1 hla.2.1, (isPub_publishable hA tr).1,
        (isPub_publishable hB tr).1, hgx.1, hgb.1, (pub_publishable _ _).1⟩)
  have hk : h(⟪(pub "g" ^ₜ σ.eb) ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B, pub "g" ^ₜ σ.ex, pub "g" ^ₜ σ.eb,
      pub "UM1"⟫).Invariant tr := by rw [eh]; exact hash_Invariant hx
  have hacc : accI1 (UM1_I_Complete.sid σ fr) (UM1_I_Complete.k σ fr) tr :=
    ⟨σ.A, σ.B, σ.ex, σ.ea, σ.eb, rfl, he, hla, hlb, rfl⟩
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [UM1_I_Complete, List.mem_singleton] at ha
    subst ha
    exact ⟨hk, .inl ⟨rfl, hacc⟩⟩
  have hj := actionAt_of_loggedAt hlog
    (a := Action.UM1_Complete (UM1_I_Complete.sid σ fr) (pub "I") (UM1_I_Complete.k σ fr)) (by simp [UM1_I_Complete])
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [UM1_I_Complete, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · trivial
    · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, .inr (eh _)⟩, ⟨tr.length, .inr ⟨⟨_, hj⟩, σ.B, _, rfl⟩⟩⟩
  · intro m hm
    simp only [UM1_I_Complete, List.mem_singleton] at hm
    subst hm
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hB tr', isPub_publishable hA tr', Bytes.Publishable.mono_fast _ _ _ hle hgx⟩⟩

theorem um1rcomp_ok (hbd : BytesDisjoint) : RuleInvF UM1_R_Complete (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  simp only [UM1_R_Complete] at hwf
  obtain ⟨hXn, hB, hebf, hA, heaf⟩ := hwf
  simp only [UM1_R_Complete, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨hX, hlb, l, hpl, hla⟩ := hprems
  obtain rfl := gx_left hbd (view_of_fresh hbd heaf) hpl
  have hga := gx_publishable hbd hla.2 ltk_ne
  have hgb := gx_publishable hbd hlb.2 ltk_ne
  have hx : ⟪σ.X ^ₜ σ.eb, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.eb, pub "UM1"⟫.Invariant tr :=
    tuple_InvariantAC sig_knownAC rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant hX.1 hlb.2.1, dhOf_Invariant hga.1 hlb.2.1, (isPub_publishable hA tr).1,
        (isPub_publishable hB tr).1, hX.1, hgb.1, (pub_publishable _ _).1⟩)
  have hk : h(⟪σ.X ^ₜ σ.eb, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B, σ.X, pub "g" ^ₜ σ.eb, pub "UM1"⟫).Invariant tr := by
    rw [eh]; exact hash_Invariant hx
  have hacc : accR1 (UM1_R_Complete.sid σ fr) (UM1_R_Complete.k σ fr) tr :=
    ⟨σ.B, σ.A, σ.X, σ.ea, σ.eb, rfl, hXn, hX, hla, hlb, rfl⟩
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [UM1_R_Complete, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact ⟨hk, .inr ⟨rfl, hacc⟩⟩
  have hj := actionAt_of_loggedAt hlog
    (a := Action.UM1_Complete (UM1_R_Complete.sid σ fr) (pub "R") (UM1_R_Complete.k σ fr)) (by simp [UM1_R_Complete])
  refine ⟨?_, by simp [UM1_R_Complete]⟩
  intro c hc
  simp only [UM1_R_Complete, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, .inr (eh _)⟩, ⟨tr.length, .inr ⟨⟨_, hj⟩, σ.A, σ.X, rfl⟩⟩⟩⟩

theorem um1iexp_ok : RuleInv UM1_I_Expire (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, UM1_I_Expire, ActInv.inv],
    fun _ _ _ _ => ⟨by simp [UM1_I_Expire], by simp [UM1_I_Expire]⟩⟩⟩

theorem um1rexp_ok : RuleInv UM1_R_Expire (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, UM1_R_Expire, ActInv.inv],
    fun _ _ _ _ => ⟨by simp [UM1_R_Expire], by simp [UM1_R_Expire]⟩⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact ⟨_, reg_ok hbd⟩
  · exact ⟨_, iact_ok hbd⟩
  · exact ⟨_, icomp_ok hbd⟩
  · exact ⟨_, iexp_ok.toF⟩
  · exact ⟨_, ract_ok hbd⟩
  · exact ⟨_, rcomp_ok hbd⟩
  · exact ⟨_, rexp_ok.toF⟩
  · exact ⟨_, um1iact_ok⟩
  · exact ⟨_, um1icomp_ok hbd⟩
  · exact ⟨_, um1iexp_ok.toF⟩
  · exact ⟨_, um1rcomp_ok hbd⟩
  · exact ⟨_, um1rexp_ok.toF⟩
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

theorem tuple7_inj {a b c d e f g a' b' c' d' e' f' g' : Bytes}
    (h : ⟪a, b, c, d, e, f, g⟫ = ⟪a', b', c', d', e', f', g'⟫) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' := by
  have := tuple_inj_of_free pair_free (by simp) h
  simpa using this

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

/-- A reveal of the key of `s` (`BeforeExpire(s)`) is before the expiry of `s`, if any
    (`corrupt_and_reveal_not_too_early`). -/
theorem before_expire {tr : ExecTrace} (hres : Restrictions tr) {s : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.BeforeExpire s))) :
    ¬∃ l, ActionAt tr l (LAction.user (Action.Expire s)) ∧ l < i := by
  rintro ⟨l, hl, hli⟩
  have := hres.2.2.2.1.2 i l s ⟨hi, hl⟩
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
theorem reveal_self {trP : ProofTrace} (hres : Restrictions trP.erase) {A B cm : Bytes} {i' : Nat}
    (hi' : ActionAt trP.erase i' (LAction.user (Action.BeforeExpire ⟪pub "UM3", A, B, cm⟫)))
    (hr : ActionAt trP.erase i' (LAction.user (Action.SessionKeyReveal ⟪pub "UM3", A, B, cm⟫)) ∨
      ActionAt trP.erase i' (LAction.user (Action.Corrupt A))) :
    Concl trP.erase A B cm := by
  rcases hr with hr | hc
  · exact .inl ⟨i', hr⟩
  · exact .inr (.inl ⟨i', hc, before_expire hres hi'⟩)

/-- The key's revealing session is a matching session. -/
theorem reveal_match {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase)
    {A B ks A0 B0 X Y : Bytes} {i' j' : Nat} (hcmN : IsNormal sig (comm ks A0 B0 X Y))
    (hS : ActionAt trP.erase j' (LAction.user (Action.Sid ⟪pub "UM3", B, A, comm ks A0 B0 X Y⟫)))
    (hi' : ActionAt trP.erase i' (LAction.user (Action.BeforeExpire ⟪pub "UM3", B, A, comm ks A0 B0 X Y⟫)))
    (hr : ActionAt trP.erase i' (LAction.user (Action.SessionKeyReveal ⟪pub "UM3", B, A, comm ks A0 B0 X Y⟫)) ∨
      ActionAt trP.erase i' (LAction.user (Action.Corrupt B))) :
    Concl trP.erase A B (comm ks A0 B0 X Y) := by
  refine .inr (.inr (.inr (.inl ⟨j', _, _, hcmN, hS, rfl, .inr rfl, not_updated hinv, ?_⟩)))
  rcases hr with hr | hc
  · exact .inl ⟨i', hr⟩
  · exact .inr (.inl ⟨i', hc, before_expire hres hi'⟩)

/-- A one-pass session's key is a hash `h(⟪…, "UM1"⟫)`. -/
theorem um1_key {trP : ProofTrace} (hinv : trP.Invariant) {tid role k : Bytes} {j : Nat}
    (h : ActionAt trP.erase j (LAction.user (Action.UM1_Complete tid role k))) :
    ∃ d1 d2 d3 d4 d5 d6, k = node "h" [⟪d1, d2, d3, d4, d5, d6, pub "UM1"⟫] := by
  obtain ⟨-, -, -, -, hC⟩ := act_inv hinv h
  rcases hC with ⟨-, A1, B1, ex1, ea1, eb1, -, -, -, -, rfl⟩ | ⟨-, B1, A1, X1, ea1, eb1, -, -, -, -, -, -, rfl⟩
  · exact ⟨_, _, _, _, _, _, eh _⟩
  · exact ⟨_, _, _, _, _, _, eh _⟩

/-- A three-pass session's key is `second(h(⟪…, "UM3"⟫))`. -/
theorem um3_key {trP : ProofTrace} (hinv : trP.Invariant) {tid role k : Bytes} {j : Nat}
    (h : ActionAt trP.erase j (LAction.user (Action.Complete tid role k))) :
    ∃ d1 d2 d3 d4 d5 d6, k = node "second" [node "h" [⟪d1, d2, d3, d4, d5, d6, pub "UM3"⟫]] := by
  obtain ⟨-, -, -, -, -, hC⟩ := act_inv hinv h
  rcases hC with ⟨-, A1, B1, ex1, ea1, eb1, Y1, -, -, -, -, -, -, -, -, rfl, -⟩ |
    ⟨-, B1, A1, ey1, ea1, eb1, X1, -, -, -, -, -, -, -, -, rfl, -⟩
  · exact ⟨_, _, _, _, _, _, key_node _⟩
  · exact ⟨_, _, _, _, _, _, key_node _⟩

/-- **A revealed session with the key of the session `⟪"UM3", A, B, cm⟫`** (of the initiator `A0` and the
    responder `B0`, with `kstring = h(x)`): it has the same identifier or the matching one, as the key
    gives the agents, the half-keys and the confirmations. -/
theorem reveal_case {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase)
    {A B A0 B0 X Y d1 d2 : Bytes} (hAB : (A = A0 ∧ B = B0) ∨ (A = B0 ∧ B = A0))
    (hcmN : IsNormal sig (comm h(⟪d1, d2, A0, B0, X, Y, pub "UM3"⟫) A0 B0 X Y))
    (hrev : (revLabel (node "second" [node "h" [⟪d1, d2, A0, B0, X, Y, pub "UM3"⟫]])).IsCorrupt trP.erase) :
    Concl trP.erase A B (comm h(⟪d1, d2, A0, B0, X, Y, pub "UM3"⟫) A0 B0 X Y) := by
  obtain ⟨tid, A', i', j', hd, hi', hr⟩ := hrev
  rcases hd with ⟨⟨role', hj'⟩, B', c', htid⟩ | ⟨⟨role', hj'⟩, -⟩
  rotate_left
  · obtain ⟨_, _, _, _, _, _, hk⟩ := um1_key hinv hj'
    have := (node_inj hk).1
    simp at this
  obtain ⟨ri, hri, -, -, hsid, hC⟩ := act_inv hinv hj'
  have hS : ActionAt trP.erase j' (LAction.user (Action.Sid tid)) := ⟨ri, hri, hsid⟩
  have hkey : ∀ {x : Bytes}, node "second" [node "h" [⟪d1, d2, A0, B0, X, Y, pub "UM3"⟫]] = second(h(x)) →
      h(x) = h(⟪d1, d2, A0, B0, X, Y, pub "UM3"⟫) ∧ x = ⟪d1, d2, A0, B0, X, Y, pub "UM3"⟫ := by
    intro x hx
    rw [key_node] at hx
    have h1 := (node_inj hx).2
    simp only [List.cons.injEq, and_true] at h1
    have h2 := (node_inj h1).2
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    exact ⟨rfl, rfl⟩
  have key : tid = ⟪pub "UM3", A0, B0, comm h(⟪d1, d2, A0, B0, X, Y, pub "UM3"⟫) A0 B0 X Y⟫ ∨
      tid = ⟪pub "UM3", B0, A0, comm h(⟪d1, d2, A0, B0, X, Y, pub "UM3"⟫) A0 B0 X Y⟫ := by
    rcases hC with ⟨-, A1, B1, ex1, ea1, eb1, Y1, rfl, -, -, -, -, -, -, -, hk1, -⟩ |
      ⟨-, B1, A1, ey1, ea1, eb1, X1, rfl, -, -, -, -, -, -, -, hk1, -⟩
    · unfold ksI at hk1
      obtain ⟨h1, h2⟩ := hkey hk1
      obtain ⟨-, -, rfl, rfl, rfl, rfl, -⟩ := tuple7_inj h2
      left
      unfold ksI
      rw [h1]
    · unfold ksR at hk1
      obtain ⟨h1, h2⟩ := hkey hk1
      obtain ⟨-, -, rfl, rfl, rfl, rfl, -⟩ := tuple7_inj h2
      right
      unfold ksR
      rw [h1]
  rcases key with rfl | rfl <;> obtain ⟨-, rfl, -, -⟩ := tuple4_inj htid <;>
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact reveal_self hres hi' hr
  · exact reveal_match hinv hres hcmN hS hi' hr
  · exact reveal_match hinv hres hcmN hS hi' hr
  · exact reveal_self hres hi' hr

/-- A three-pass session's `kstring` has no one-pass session's key. -/
theorem no_um1_rev {trP : ProofTrace} (hinv : trP.Invariant) {d1 d2 d3 d4 d5 d6 : Bytes} {trL : ExecTrace}
    (hle : trL ≤ trP.erase)
    (h : (revLabel (node "h" [⟪d1, d2, d3, d4, d5, d6, pub "UM3"⟫])).IsCorrupt trL) : False := by
  obtain ⟨tid, A', i', j', hd, -, -⟩ := h
  rcases hd with ⟨⟨role', hj'⟩, -⟩ | ⟨⟨role', hj'⟩, -⟩
  · obtain ⟨_, _, _, _, _, _, hk⟩ := um3_key hinv (actionAt_later hle hj')
    have := (node_inj hk).1
    simp at this
  · obtain ⟨_, _, _, _, _, _, hk⟩ := um1_key hinv (actionAt_later hle hj')
    have := (tuple7_inj ((node_inj hk).2 |> List.cons.inj |>.1)).2.2.2.2.2.2
    exact pub_ne (by decide) this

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
      rcases hc with (hc | hc) | (hr1 | hr3)
      · exact (show False from hc).elim
      · have h' := tuple_corruptAC sig_knownAC rfl hc ((pub "g" ^ₜ eb1) ^ₜ ea1) (by simp)
        rcases dh_corrupt hbd (view_of_fresh hbd hla1.1) (view_of_fresh hbd hlb1.1) h' with h' | h'
        · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hla1 h'
          exact .inr ⟨c, hlt, .inl hc⟩
        · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hlb1 h'
          exact .inr ⟨c, hlt, .inr hc⟩
      · exact (no_um1_rev hinv (prefix_erase_le trP j0) hr1).elim
      · exact .inl (reveal_case hinv hres (.inl ⟨rfl, rfl⟩) hn1
          ((revLabel _).isCorrupt_mono _ _ (prefix_erase_le trP j0) hr3))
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
      rcases hc with (hc | hc) | (hr1 | hr3)
      · exact (show False from hc).elim
      · have h' := tuple_corruptAC sig_knownAC rfl hc ((pub "g" ^ₜ ea1) ^ₜ eb1) (by simp)
        rcases dh_corrupt hbd (view_of_fresh hbd hlb1.1) (view_of_fresh hbd hla1.1) h' with h' | h'
        · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hlb1 h'
          exact .inr ⟨c, hlt, .inl hc⟩
        · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hla1 h'
          exact .inr ⟨c, hlt, .inr hc⟩
      · exact (no_um1_rev hinv (prefix_erase_le trP j0) hr1).elim
      · exact .inl (reveal_case hinv hres (.inr ⟨rfl, rfl⟩) hn1
          ((revLabel _).isCorrupt_mono _ _ (prefix_erase_le trP j0) hr3))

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
    rcases hc with (hc | hc) | (hr1 | hr3)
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
    · exact (no_um1_rev hinv (Trace.le_refl _) hr1).elim
    · exact reveal_case hinv hres (.inl ⟨rfl, rfl⟩) hn hr3
  · -- a responder's session: its actor `A` is the responder, `B` the initiator
    obtain ⟨-, rfl, rfl, rfl⟩ := tuple4_inj hs
    have hk2' := hk2
    rw [esecond, ksR, eh] at hk2'
    rw [esecond, gen_corrupt (.inr rfl), ksR, eh, hash_label] at hc
    simp only [Label.isCorrupt_join] at hc
    rcases hc with (hc | hc) | (hr1 | hr3)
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
    · exact (no_um1_rev hinv (Trace.le_refl _) hr1).elim
    · exact reveal_case hinv hres (.inr ⟨rfl, rfl⟩) hn hr3

/-! ## `CK_secure`: the one-pass sessions (as in `UMOnePassFixProofs`) -/

theorem tuple3_inj {a b c a' b' c' : Bytes} (h : ⟪a, b, c⟫ = ⟪a', b', c'⟫) : a = a' ∧ b = b' ∧ c = c' := by
  have := tuple_inj_of_free pair_free (by simp) h
  simpa using this

/-- A one-pass initiator's identifier `⟪A, B, g^ex⟫` is no three-pass session's, so it never expires. -/
theorem no_expire1 (hbd : BytesDisjoint) {trP : ProofTrace} (hinv : trP.Invariant) {A B ex : Bytes}
    (hex : isFresh ex = true) : ¬∃ l, ActionAt trP.erase l (LAction.user (Action.Expire ⟪A, B, pub "g" ^ₜ ex⟫)) := by
  rintro ⟨l, hl⟩
  obtain ⟨_, -, -, j0, role0, k0, hj0⟩ := act_inv hinv hl
  rw [Trace.erase_prefix] at hj0
  obtain ⟨-, hj0⟩ := actionAt_prefix hj0
  obtain ⟨-, -, -, -, -, hC⟩ := act_inv hinv hj0
  have key : ∀ {p q r c : Bytes}, ⟪A, B, pub "g" ^ₜ ex⟫ = ⟪p, q, r, c⟫ → False := by
    intro p q r c h
    have h' : ⟪A, ⟪B, pub "g" ^ₜ ex⟫⟫ = ⟪p, ⟪q, ⟪r, c⟫⟫⟫ := h
    exact gx_ne_pair hbd hex (tuple2_inj (tuple2_inj h').2).2
  rcases hC with ⟨-, A1, B1, ex1, ea1, eb1, Y1, hs, -⟩ | ⟨-, B1, A1, ey1, ea1, eb1, X1, hs, -⟩
  · exact key hs
  · exact key hs

/-- A component of a known one-pass session key is corrupt, with its label on the whole trace. -/
theorem comp_corrupt1 {trP : ProofTrace} {k : Nat} {xs : List Bytes}
    (h2 : (node "h" [tuple sig xs]).Invariant (trP.prefix k))
    (hc : ((tuple sig xs).label (trP.prefix k)).IsCorrupt trP.erase) (d : Bytes) (hd : d ∈ xs) :
    (d.label trP).IsCorrupt trP.erase := by
  have h := tuple_corruptAC sig_knownAC rfl hc d hd
  have hi := tuple_args_InvariantAC sig_knownAC rfl (gen_args_Invariant h2) d hd
  rwa [label_trP (Bytes.wellFormed_of_invariant _ _ hi)] at h

/-- A one-pass session's hashed values give no three-pass session's key. -/
theorem no_um3_rev {trP : ProofTrace} (hinv : trP.Invariant) {d1 d2 d3 d4 d5 d6 : Bytes}
    (h : (revLabel (node "second" [node "h" [⟪d1, d2, d3, d4, d5, d6, pub "UM1"⟫]])).IsCorrupt trP.erase) : False := by
  obtain ⟨tid, A', i', j', hd, -, -⟩ := h
  rcases hd with ⟨⟨role', hj'⟩, -⟩ | ⟨⟨role', hj'⟩, -⟩
  · obtain ⟨_, _, _, _, _, _, hk⟩ := um3_key hinv hj'
    have h1 := (node_inj hk).2
    simp only [List.cons.injEq, and_true] at h1
    have h2 := (node_inj h1).2
    simp only [List.cons.injEq, and_true] at h2
    exact pub_ne (by decide) (tuple7_inj h2).2.2.2.2.2.2
  · obtain ⟨_, _, _, _, _, _, hk⟩ := um1_key hinv hj'
    have := (node_inj hk).1
    simp at this

/-- **`CK_secure`**, proven with Bob DyLean's methodology: a known one-pass session key has a corrupt
    Diffie-Hellman component, which needs a corrupt long-term key, or was revealed by a session that
    derived it, which is the test session or its partner. -/
theorem CK_secure_proof : CK_secure := by
  have hbd : BytesDisjoint := bytes_disjoint
  rintro tr h _ hres i j role A B X k s sp ⟨⟨⟨hi, hK⟩, rfl⟩, rfl⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  obtain ⟨-, -, -, -, hC⟩ := act_inv hinv hi
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rcases hC with ⟨rfl, A', B', ex, ea, eb, hs, he, hla, hlb, rfl⟩ |
    ⟨rfl, B', A', X', ea, eb, hs, hXn, hXp, hla, hlb, rfl⟩
  · -- an initiator's session `<A, B, g^ex>`
    obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hs
    by_cases hB : ∃ c, ActionAt trP.erase c (LAction.user (Action.Corrupt B))
    · exact .inl (.inr ⟨rfl, .inr hB⟩)
    rw [eh] at hc hk2
    rw [hash_label] at hc
    simp only [Label.isCorrupt_join] at hc
    rcases hc with (hc | hc) | (hr1 | hr3)
    · exact (show False from hc).elim
    · -- `(g^eb)^ex` is corrupt: `ex` or `eb` is
      have hy := comp_corrupt1 hk2 hc ((pub "g" ^ₜ eb) ^ₜ ex) (by simp)
      rcases dh_corrupt hbd (view_of_fresh hbd he.1) (view_of_fresh hbd hlb.1) hy with h' | h'
      · exact (eph_nc he h').elim
      · exact (hB (ltk_corrupted hlb h')).elim
    · -- a one-pass session with the same key revealed it
      obtain ⟨tid, A3, i', j', hd, hi', hr⟩ := hr1
      rcases hd with ⟨⟨role', hj'⟩, -⟩ | ⟨⟨role', hj'⟩, B3, X3, htid⟩
      · obtain ⟨_, _, _, _, _, _, hk⟩ := um3_key hinv hj'
        have := (node_inj hk).1
        simp at this
      obtain ⟨-, -, -, -, hC'⟩ := act_inv hinv hj'
      rcases hC' with ⟨-, A2, B2, ex2, ea2, eb2, rfl, he2, -, -, hk'⟩ |
        ⟨-, B2, A2, X2, ea2, eb2, rfl, -, -, -, -, hk'⟩
      · -- an initiator: the session itself
        rw [eh] at hk'
        have hx := (node_inj hk').2
        simp only [List.cons.injEq, and_true] at hx
        obtain ⟨-, -, rfl, rfl, hX, -, -⟩ := tuple7_inj hx
        obtain rfl := gx_left hbd (view_of_fresh hbd he.1) hX
        obtain ⟨rfl, -, -⟩ := tuple3_inj htid
        rcases hr with hr | hr
        · exact .inl (.inl (.inl ⟨i', hr⟩))
        · exact .inl (.inr ⟨rfl, .inl (.inl ⟨i', hr, .inr (no_expire1 hbd hinv he.1)⟩)⟩)
      · -- a responder: the partner
        rw [eh] at hk'
        have hx := (node_inj hk').2
        simp only [List.cons.injEq, and_true] at hx
        obtain ⟨-, -, rfl, rfl, rfl, -, -⟩ := tuple7_inj hx
        obtain ⟨rfl, -, -⟩ := tuple3_inj htid
        rcases hr with hr | hr
        · exact .inl (.inl (.inr ⟨i', hr⟩))
        · exact (hB ⟨i', hr⟩).elim
    · exact (no_um3_rev hinv hr3).elim
  · -- a responder's session `<A, B, X>` (actor `A`, peer `B`)
    obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hs
    by_cases hA : ∃ c, ActionAt trP.erase c (LAction.user (Action.Corrupt A))
    · exact .inr (.inl (.inl ⟨rfl, hA⟩))
    have hac : ¬ (eb.label trP).IsCorrupt trP.erase := fun h' => hA (ltk_corrupted hlb h')
    rw [eh] at hc hk2
    rw [hash_label] at hc
    simp only [Label.isCorrupt_join] at hc
    rcases hc with (hc | hc) | (hr1 | hr3)
    · exact (show False from hc).elim
    · have hy1 := comp_corrupt1 hk2 hc (X ^ₜ eb) (by simp)
      have hy2 := comp_corrupt1 hk2 hc ((pub "g" ^ₜ ea) ^ₜ eb) (by simp)
      have hBc : ∃ c, ActionAt trP.erase c (LAction.user (Action.Corrupt B)) := by
        rcases dh_corrupt hbd (view_of_fresh hbd hlb.1) (view_of_fresh hbd hla.1) hy2 with h' | h'
        · exact (hac h').elim
        · exact ltk_corrupted hla h'
      by_cases hI : ∃ kt k_, ActionAt trP.erase kt (LAction.user (Action.UM1_Complete ⟪B, A, X⟫ (pub "I") k_))
      · exfalso
        obtain ⟨kt, k_, hI⟩ := hI
        obtain ⟨-, -, -, -, hC''⟩ := act_inv hinv hI
        rcases hC'' with ⟨-, A3, B3, ex3, -, -, h3, he3, -⟩ | ⟨h3, -⟩
        · obtain ⟨-, -, rfl⟩ := tuple3_inj h3
          rcases dh_corrupt hbd (view_of_fresh hbd hlb.1) (view_of_fresh hbd he3.1) hy1 with h' | h'
          · exact hac h'
          · exact eph_nc he3 h'
        · exact absurd h3 (pub_ne (by decide))
      · exact .inr (.inr ⟨hI, hBc⟩)
    · obtain ⟨tid, A3, i', j', hd, hi', hr⟩ := hr1
      rcases hd with ⟨⟨role', hj'⟩, -⟩ | ⟨⟨role', hj'⟩, B3, X3, htid⟩
      · obtain ⟨_, _, _, _, _, _, hk⟩ := um3_key hinv hj'
        have := (node_inj hk).1
        simp at this
      obtain ⟨-, -, -, -, hC'⟩ := act_inv hinv hj'
      rcases hC' with ⟨rfl, A2, B2, ex2, ea2, eb2, rfl, he2, -, -, hk'⟩ |
        ⟨-, B2, A2, X2, ea2, eb2, rfl, -, -, -, -, hk'⟩
      · -- an initiator: the partner
        rw [eh] at hk'
        have hx := (node_inj hk').2
        simp only [List.cons.injEq, and_true] at hx
        obtain ⟨-, -, rfl, rfl, rfl, -, -⟩ := tuple7_inj hx
        obtain ⟨rfl, -, -⟩ := tuple3_inj htid
        rcases hr with hr | hr
        · exact .inl (.inl (.inr ⟨i', hr⟩))
        · exact .inr (.inl (.inr ⟨j', _, hj', .inl ⟨i', hr, .inr (no_expire1 hbd hinv he2.1)⟩⟩))
      · -- a responder: the session itself
        rw [eh] at hk'
        have hx := (node_inj hk').2
        simp only [List.cons.injEq, and_true] at hx
        obtain ⟨-, -, rfl, rfl, rfl, -, -⟩ := tuple7_inj hx
        obtain ⟨rfl, -, -⟩ := tuple3_inj htid
        rcases hr with hr | hr
        · exact .inl (.inl (.inl ⟨i', hr⟩))
        · exact (hA ⟨i', hr⟩).elim
    · exact (no_um3_rev hinv hr3).elim

end UM_three_pass_combined_fixed

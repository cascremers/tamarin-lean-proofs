/-
  Design document §14 item 38 (D204, D205): `eCK_key_secrecy` of
  `examples/csf26-ac/multiset-UD/dh/DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.spthy` (and its identical copy in `fast/`), the copy whose
  multiset union is the user-defined AC symbol `add`, with Bob DyLean's labels: the proof of `Distribution/examples/ake/dh/DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching/Proofs.lean` ported
  (`scripts/port_ac_multiset.py`; `KnownEqsAC` and the `_ac` proof setup). The printed rules have no `let`s:
  the original's `Init_NAXOS_2.kstring`, `….key`, `….conf`, … are defined here from the original's `let`s
  (`@[simp]`), and each rewriting equation `eX` about one also has an unfolded copy `eX'` for the printed
  terms; the statement's connectives nest to the left, which the final step converts from the original's
  (`Concl`). The original's description follows.
-/
/-
  Design document §16 (D95): the lemma `eCK_key_secrecy` of
  `examples/ake/dh/DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.spthy`, proven with Bob DyLean's
  methodology, without hypotheses: the proof of `DHKEA_NAXOS_C_eCK_PFS_partially_matching`
  (`DhkeaNaxosCPartiallyMatchingProofs.lean`), where the attacker may also register any public key for an
  agent (`generate_ltk_dishonest`).

  A registered public key is an honest key `g^l`, or any publishable value whose registering event logged
  only `RegKey(A)` (`pkOk`). An agent with `Honest(A)` registered its key honestly: `RegKeyUnique` makes its
  registrations one, and that event logged `Honest(A)` (`pk_honest`). The test session's agents are honest,
  and so are the peers of the sessions the proof meets (a session with the test's key or a matching one).
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import Distribution.examples.csf26_ac.Shared.ACDhkeaNaxosCKeyregPartiallyMatching
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching

#tamarin_proof_traces roles [("h2", Tamarin.Role.hash)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.RevealLtk A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "NXCLtk", tag := "", data := some A }

def ephLabel (s : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.RevealEphk s))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ephUsage : Usage := { type := "NXCEph", tag := "", data := none }

/-- Corrupt once a session that accepted the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ s i j, ActionAt tr i (LAction.user (Action.RevealSessk s)) ∧
    ActionAt tr j (LAction.user (Action.Accept s k))
  isCorrupt_mono _ _ hle := fun ⟨s, i, j, hi, hj⟩ => ⟨s, i, j, actionAt_later hle hi, actionAt_later hle hj⟩

/-- An honest confirmation `h2(x)`: a responder's (whose first identifier has the half-keys of `x`), or an
    initiator's (whose identifier has `h2(x)`). -/
def honestConf (x : Bytes) (tr : ExecTrace) : Prop :=
  (∃ i s B A X Y, ActionAt tr i (LAction.user (Action.Sid s
      ⟪B, A, add(⟪pub "1", X⟫, ⟪pub "2", Y⟫), pub "Respo", pub "NAXOS_C"⟫)) ∧
    ∃ k, x = ⟪k, pub "R", B, A, Y, X, pub "NAXOS_C"⟫) ∨
  (∃ i s B A X Y, ActionAt tr i (LAction.user (Action.Sid s
      ⟪B, A, add(⟪pub "1", X⟫, ⟪pub "2", Y⟫), pub "Respo", pub "DHKEA"⟫)) ∧
    ∃ k d, x = ⟪k, d, pub "R", B, A, Y, X, pub "DHKEA"⟫) ∨
  (∃ i s A B X Y proto, ActionAt tr i (LAction.user (Action.Sid s
      ⟪A, B, add(add(⟪pub "1", X⟫, ⟪pub "2", Y⟫), ⟪pub "3", ⟪A, h2(x)⟫⟫), pub "Init", proto⟫)))

theorem honestConf_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {x : Bytes} (h : honestConf x tr1) :
    honestConf x tr2 := by
  rcases h with ⟨i, s, B, A, X, Y, h, hx⟩ | ⟨i, s, B, A, X, Y, h, hx⟩ | ⟨i, s, A, B, X, Y, p, h⟩
  · exact .inl ⟨i, s, B, A, X, Y, actionAt_later hle h, hx⟩
  · exact .inr (.inl ⟨i, s, B, A, X, Y, actionAt_later hle h, hx⟩)
  · exact .inr (.inr ⟨i, s, A, B, X, Y, p, actionAt_later hle h⟩)

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  hashLabel x := revLabel (node "second" [node "h" [x]])
  ucommit f _ := f = "h2"
  uhashPred f x tr := f = "h2" ∧ honestConf x tr.erase

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  uhashPred_later := .inr (by
    intro _ _ _ f x tr1 tr2 _ hle h
    exact ⟨h.1, honestConf_later (Trace.erase.mono tr1 tr2 hle) h.2⟩)

#tamarin_proof_bytes

/-! ## Messages of the sessions -/

/-- `g^z`. -/
abbrev gx (z : Bytes) : Bytes := pub "g" ^ₜ z

/-- The exponent `h1(<e, l>)`. -/
abbrev hx (e l : Bytes) : Bytes := h1(⟪e, l⟫)

/-- The messages of a responder's first identifier. -/
def com2 (X Y : Bytes) : Bytes := add(⟪pub "1", X⟫, ⟪pub "2", Y⟫)

/-- The messages of a completed session's identifier. -/
def com3 (X Y A c : Bytes) : Bytes := add(add(⟪pub "1", X⟫, ⟪pub "2", Y⟫), ⟪pub "3", ⟪A, c⟫⟫)

/-- The `kstring` of a NAXOS-C initiator `A` (ephemeral key `ex`, long-term key `ea`) with `B` (key `eb`). -/
def ksIN (Y ex ea KB A B : Bytes) : Bytes :=
  h(⟪Y ^ₜ ea, KB ^ₜ hx ex ea, Y ^ₜ hx ex ea, A, B, gx (hx ex ea), Y, pub "NAXOS_C"⟫)

/-- The `kstring` of a NAXOS-C responder `B` (ephemeral key `ey`, long-term key `eb`) with `A` (key `ea`). -/
def ksRN (X ey eb KA A B : Bytes) : Bytes :=
  h(⟪KA ^ₜ hx ey eb, X ^ₜ eb, X ^ₜ hx ey eb, A, B, X, gx (hx ey eb), pub "NAXOS_C"⟫)

/-- The `kstring` of a DHKEA initiator. -/
def ksID (Y ex ea A B : Bytes) : Bytes := h(⟪Y ^ₜ hx ex ea, A, B, gx (hx ex ea), Y, pub "DHKEA"⟫)

/-- The `kstring` of a DHKEA responder. -/
def ksRD (X ey eb A B : Bytes) : Bytes := h(⟪X ^ₜ hx ey eb, A, B, X, gx (hx ey eb), pub "DHKEA"⟫)

/-- The arguments of the initiator's NAXOS-C confirmation. -/
def cIN (ks A B X Y : Bytes) : Bytes := ⟪first(ks), pub "I", A, B, X, Y, pub "NAXOS_C"⟫

/-- The arguments of the responder's NAXOS-C confirmation. -/
def cRN (ks A B X Y : Bytes) : Bytes := ⟪first(ks), pub "R", B, A, Y, X, pub "NAXOS_C"⟫

/-- The arguments of the initiator's DHKEA confirmation (`d`: `Y^ea`, or `KA^ey'`). -/
def cID (ks d A B X Y : Bytes) : Bytes := ⟪first(ks), d, pub "I", A, B, X, Y, pub "DHKEA"⟫

/-- The arguments of the responder's DHKEA confirmation (`d`: `X^eb`, or `KB^ex'`). -/
def cRD (ks d A B X Y : Bytes) : Bytes := ⟪first(ks), d, pub "R", B, A, Y, X, pub "DHKEA"⟫

/-! ## Invariants of facts and actions -/

/-- `l` is the fresh value of the position before a `RegKey(A)` action (D62). -/
def keyReg (A l : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.RegKey A)) ∧ l = freshAt (j - 1)

theorem keyReg_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {A l : Bytes} (h : keyReg A l tr1) :
    keyReg A l tr2 :=
  let ⟨j, hj, hl⟩ := h; ⟨j, actionAt_later hle hj, hl⟩

/-- A registered long-term key of `A`. -/
def ltkR (l A : Bytes) (tr : ProofTrace) : Prop :=
  isFresh l = true ∧ (l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr) ∧
    keyReg A l tr.erase

theorem ltkR_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {l A : Bytes} (h : ltkR l A tr1) : ltkR l A tr2 :=
  ⟨h.1, lift3 hle h.2.1, keyReg_later (Trace.erase.mono _ _ hle) h.2.2⟩

/-- An ephemeral key. -/
def ephOk (e : Bytes) (tr : ProofTrace) : Prop :=
  isFresh e = true ∧ (e.Invariant tr ∧ e.label tr = ephLabel e ∧ e.HasUsage ephUsage tr)

theorem ephOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {e : Bytes} (h : ephOk e tr1) : ephOk e tr2 :=
  ⟨h.1, lift3 hle h.2⟩

/-- A received confirmation `h2(x)`: an honest session's, or `x` was publishable. -/
def confOk (x : Bytes) (tr : ProofTrace) : Prop := x.Publishable tr ∨ honestConf x tr.erase

/-- The responder's first step with the ephemeral key `s` is the event after its fresh value. -/
def genR (s B A X Y proto : Bytes) (tr : ExecTrace) : Prop :=
  ∃ t, s = freshAt t ∧ ActionAt tr (t + 1) (LAction.user (Action.Sid s ⟪B, A, com2 X Y, pub "Respo", proto⟫))

theorem genR_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {s B A X Y proto : Bytes} (h : genR s B A X Y proto tr1) :
    genR s B A X Y proto tr2 :=
  let ⟨t, ht, h⟩ := h; ⟨t, ht, actionAt_later hle h⟩

/-- `A`'s key was registered by the attacker: the registering event logged only `RegKey(A)`. -/
def dishonestReg (A : Bytes) (tr : ExecTrace) : Prop :=
  ∃ (j : Nat) (ri : RuleInstance Action), tr.EventLoggedAt ri j ∧ ri.actions = [LAction.user (Action.RegKey A)]

/-- A public key registered for `A`: an honest key `g^l`, or a publishable value registered by the attacker. -/
def pkOk (A p : Bytes) (tr : ProofTrace) : Prop :=
  (∃ l, p = gx l ∧ ltkR l A tr) ∨ (p.Publishable tr ∧ dishonestReg A tr.erase)

theorem pkOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {A p : Bytes} (h : pkOk A p tr1) : pkOk A p tr2 := by
  rcases h with ⟨l, rfl, h⟩ | ⟨hp, j, ri, hri, hacts⟩
  · exact .inl ⟨l, rfl, ltkR_later hle h⟩
  · exact .inr ⟨Bytes.Publishable.mono_fast _ _ _ hle hp, j, ri,
      Trace.EventLoggedAt.mono ri j _ _ (Trace.erase.mono _ _ hle) hri, hacts⟩

/-- The initiator's first step with the ephemeral key `s` is the event after its fresh value. -/
def genI (s A B X proto : Bytes) (tr : ExecTrace) : Prop :=
  ∃ t, s = freshAt t ∧ ActionAt tr (t + 1) (LAction.user (Action.Sid s ⟪A, B, ⟪pub "1", X⟫, pub "Init", proto⟫))

theorem genI_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {s A B X proto : Bytes} (h : genI s A B X proto tr1) :
    genI s A B X proto tr2 :=
  let ⟨t, ht, h⟩ := h; ⟨t, ht, actionAt_later hle h⟩

/-- A NAXOS-C initiator's completed session `s`: its identifier and key (`KB`: the key registered for `B`). -/
def sessIN (s sid k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ A B ea KB Y, sid = ⟪A, B, com3 (gx (hx s ea)) Y A h2(cIN (ksIN Y s ea KB A B) A B (gx (hx s ea)) Y),
      pub "Init", pub "NAXOS_C"⟫ ∧
    k = second(ksIN Y s ea KB A B) ∧ ephOk s tr ∧ ltkR ea A tr ∧ pkOk B KB tr ∧ isPub A = true ∧
    isPub B = true ∧ IsNormal sig Y ∧ Y.Publishable tr ∧
    confOk (cRN (ksIN Y s ea KB A B) A B (gx (hx s ea)) Y) tr ∧
    IsNormal sig h2(cIN (ksIN Y s ea KB A B) A B (gx (hx s ea)) Y) ∧ genI s A B (gx (hx s ea)) (pub "NAXOS_C") tr.erase

/-- A DHKEA initiator's completed session. -/
def sessID (s sid k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ A B ea eb Y, sid = ⟪A, B, com3 (gx (hx s ea)) Y A h2(cID (ksID Y s ea A B) (Y ^ₜ ea) A B (gx (hx s ea)) Y),
      pub "Init", pub "DHKEA"⟫ ∧
    k = second(ksID Y s ea A B) ∧ ephOk s tr ∧ ltkR ea A tr ∧ pkOk B (gx eb) tr ∧ isPub A = true ∧
    isPub B = true ∧ IsNormal sig Y ∧ Y.Publishable tr ∧
    confOk (cRD (ksID Y s ea A B) (gx eb ^ₜ hx s ea) A B (gx (hx s ea)) Y) tr ∧
    IsNormal sig h2(cID (ksID Y s ea A B) (Y ^ₜ ea) A B (gx (hx s ea)) Y) ∧ genI s A B (gx (hx s ea)) (pub "DHKEA") tr.erase

/-- A NAXOS-C responder's completed session (actor `B`, peer `A`; `KA`: the key registered for `A`). -/
def sessRN (s sid k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ B A eb KA X, sid = ⟪B, A, com3 X (gx (hx s eb)) A h2(cIN (ksRN X s eb KA A B) A B X (gx (hx s eb))),
      pub "Respo", pub "NAXOS_C"⟫ ∧
    k = second(ksRN X s eb KA A B) ∧ ephOk s tr ∧ ltkR eb B tr ∧ pkOk A KA tr ∧ isPub A = true ∧
    isPub B = true ∧ IsNormal sig X ∧ X.Publishable tr ∧
    confOk (cIN (ksRN X s eb KA A B) A B X (gx (hx s eb))) tr ∧
    genR s B A X (gx (hx s eb)) (pub "NAXOS_C") tr.erase ∧
    IsNormal sig h2(cIN (ksRN X s eb KA A B) A B X (gx (hx s eb)))

/-- A DHKEA responder's completed session. -/
def sessRD (s sid k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ B A eb ea X, sid = ⟪B, A, com3 X (gx (hx s eb)) A h2(cID (ksRD X s eb A B) (gx ea ^ₜ hx s eb) A B X
      (gx (hx s eb))), pub "Respo", pub "DHKEA"⟫ ∧
    k = second(ksRD X s eb A B) ∧ ephOk s tr ∧ ltkR eb B tr ∧ pkOk A (gx ea) tr ∧ isPub A = true ∧
    isPub B = true ∧ IsNormal sig X ∧ X.Publishable tr ∧
    confOk (cID (ksRD X s eb A B) (gx ea ^ₜ hx s eb) A B X (gx (hx s eb))) tr ∧
    genR s B A X (gx (hx s eb)) (pub "DHKEA") tr.erase ∧
    IsNormal sig h2(cID (ksRD X s eb A B) (gx ea ^ₜ hx s eb) A B X (gx (hx s eb)))

/-- An initiator's first identifier: its half-key `g^h1(<s, ea>)`. -/
def sidI1 (s sid : Bytes) (tr : ProofTrace) : Prop :=
  ∃ A B ea proto, sid = ⟪A, B, ⟪pub "1", gx (hx s ea)⟫, pub "Init", proto⟫ ∧ ephOk s tr ∧ ltkR ea A tr

/-- A responder's first identifier: its half-key `g^h1(<s, eb>)`. -/
def sidR1 (s sid : Bytes) (tr : ProofTrace) : Prop :=
  ∃ B A eb X proto, sid = ⟪B, A, com2 X (gx (hx s eb)), pub "Respo", proto⟫ ∧ ephOk s tr ∧ ltkR eb B tr ∧
    IsNormal sig X ∧ isPub A = true

/-! The `let`s of the original rules, which the printed rules write out (`@[simp]`). -/

@[simp] def generate_ltk.pkA (σ : generate_ltk.Vars) (fr : Vector Bytes generate_ltk.nFresh) : Bytes :=
  (pub "g") ^ₜ (generate_ltk.ea fr)
@[simp] def Init_NAXOS_1.X (σ : Init_NAXOS_1.Vars) (fr : Vector Bytes Init_NAXOS_1.nFresh) : Bytes :=
  (pub "g") ^ₜ h1(⟪(Init_NAXOS_1.ex fr), σ.ea ⟫)
@[simp] def Init_NAXOS_2.exp (σ : Init_NAXOS_2.Vars) (fr : Vector Bytes Init_NAXOS_2.nFresh) : Bytes :=
  h1( ⟪ σ.ex, σ.ea ⟫ )
@[simp] def Init_NAXOS_2.kstring (σ : Init_NAXOS_2.Vars) (fr : Vector Bytes Init_NAXOS_2.nFresh) : Bytes :=
  h( ⟪ σ.Y ^ₜ σ.ea, σ.KB ^ₜ (Init_NAXOS_2.exp σ fr), σ.Y ^ₜ (Init_NAXOS_2.exp σ fr), σ.A, σ.B, σ.X, σ.Y, (pub "NAXOS_C") ⟫ )
@[simp] def Init_NAXOS_2.key (σ : Init_NAXOS_2.Vars) (fr : Vector Bytes Init_NAXOS_2.nFresh) : Bytes :=
  second( (Init_NAXOS_2.kstring σ fr) )
@[simp] def Init_NAXOS_2.conf (σ : Init_NAXOS_2.Vars) (fr : Vector Bytes Init_NAXOS_2.nFresh) : Bytes :=
  h2( ⟪ first( (Init_NAXOS_2.kstring σ fr) ), (pub "I"), σ.A, σ.B, σ.X, σ.Y, (pub "NAXOS_C") ⟫ )
@[simp] def Init_NAXOS_2.confB (σ : Init_NAXOS_2.Vars) (fr : Vector Bytes Init_NAXOS_2.nFresh) : Bytes :=
  h2( ⟪ first( (Init_NAXOS_2.kstring σ fr) ), (pub "R"), σ.B, σ.A, σ.Y, σ.X, (pub "NAXOS_C") ⟫ )
@[simp] def Resp_NAXOS_1.exp (σ : Resp_NAXOS_1.Vars) (fr : Vector Bytes Resp_NAXOS_1.nFresh) : Bytes :=
  h1( ⟪ (Resp_NAXOS_1.ey fr), σ.eb ⟫ )
@[simp] def Resp_NAXOS_1.Y (σ : Resp_NAXOS_1.Vars) (fr : Vector Bytes Resp_NAXOS_1.nFresh) : Bytes :=
  (pub "g") ^ₜ (Resp_NAXOS_1.exp σ fr)
@[simp] def Resp_NAXOS_1.kstring (σ : Resp_NAXOS_1.Vars) (fr : Vector Bytes Resp_NAXOS_1.nFresh) : Bytes :=
  h( ⟪ σ.KA ^ₜ (Resp_NAXOS_1.exp σ fr), σ.X ^ₜ σ.eb, σ.X ^ₜ (Resp_NAXOS_1.exp σ fr), σ.A, σ.B, σ.X, (Resp_NAXOS_1.Y σ fr), (pub "NAXOS_C") ⟫ )
@[simp] def Resp_NAXOS_1.key (σ : Resp_NAXOS_1.Vars) (fr : Vector Bytes Resp_NAXOS_1.nFresh) : Bytes :=
  second( (Resp_NAXOS_1.kstring σ fr) )
@[simp] def Resp_NAXOS_1.conf (σ : Resp_NAXOS_1.Vars) (fr : Vector Bytes Resp_NAXOS_1.nFresh) : Bytes :=
  h2( ⟪ first( (Resp_NAXOS_1.kstring σ fr) ), (pub "R"), σ.B, σ.A, (Resp_NAXOS_1.Y σ fr), σ.X, (pub "NAXOS_C") ⟫ )
@[simp] def Resp_NAXOS_1.confA (σ : Resp_NAXOS_1.Vars) (fr : Vector Bytes Resp_NAXOS_1.nFresh) : Bytes :=
  h2( ⟪ first( (Resp_NAXOS_1.kstring σ fr) ), (pub "I"), σ.A, σ.B, σ.X, (Resp_NAXOS_1.Y σ fr), (pub "NAXOS_C") ⟫ )
@[simp] def Init_DHKEA_1.X (σ : Init_DHKEA_1.Vars) (fr : Vector Bytes Init_DHKEA_1.nFresh) : Bytes :=
  (pub "g") ^ₜ h1(⟪(Init_DHKEA_1.ex fr), σ.ea ⟫)
@[simp] def Init_DHKEA_2.KB (σ : Init_DHKEA_2.Vars) (fr : Vector Bytes Init_DHKEA_2.nFresh) : Bytes :=
  (pub "g") ^ₜ σ.eb
@[simp] def Init_DHKEA_2.exp (σ : Init_DHKEA_2.Vars) (fr : Vector Bytes Init_DHKEA_2.nFresh) : Bytes :=
  h1( ⟪ σ.ex, σ.ea ⟫ )
@[simp] def Init_DHKEA_2.kstring (σ : Init_DHKEA_2.Vars) (fr : Vector Bytes Init_DHKEA_2.nFresh) : Bytes :=
  h( ⟪ σ.Y ^ₜ (Init_DHKEA_2.exp σ fr), σ.A, σ.B, σ.X, σ.Y, (pub "DHKEA") ⟫ )
@[simp] def Init_DHKEA_2.key (σ : Init_DHKEA_2.Vars) (fr : Vector Bytes Init_DHKEA_2.nFresh) : Bytes :=
  second( (Init_DHKEA_2.kstring σ fr) )
@[simp] def Init_DHKEA_2.conf (σ : Init_DHKEA_2.Vars) (fr : Vector Bytes Init_DHKEA_2.nFresh) : Bytes :=
  h2( ⟪ first( (Init_DHKEA_2.kstring σ fr) ), σ.Y ^ₜ σ.ea, (pub "I"), σ.A, σ.B, σ.X, σ.Y, (pub "DHKEA") ⟫ )
@[simp] def Init_DHKEA_2.confB (σ : Init_DHKEA_2.Vars) (fr : Vector Bytes Init_DHKEA_2.nFresh) : Bytes :=
  h2( ⟪ first( (Init_DHKEA_2.kstring σ fr) ), (Init_DHKEA_2.KB σ fr) ^ₜ (Init_DHKEA_2.exp σ fr), (pub "R"), σ.B, σ.A, σ.Y, σ.X, (pub "DHKEA") ⟫ )
@[simp] def Resp_DHKEA_1.KA (σ : Resp_DHKEA_1.Vars) (fr : Vector Bytes Resp_DHKEA_1.nFresh) : Bytes :=
  (pub "g") ^ₜ σ.lkI
@[simp] def Resp_DHKEA_1.exp (σ : Resp_DHKEA_1.Vars) (fr : Vector Bytes Resp_DHKEA_1.nFresh) : Bytes :=
  h1( ⟪ (Resp_DHKEA_1.ey fr), σ.eb ⟫ )
@[simp] def Resp_DHKEA_1.Y (σ : Resp_DHKEA_1.Vars) (fr : Vector Bytes Resp_DHKEA_1.nFresh) : Bytes :=
  (pub "g") ^ₜ (Resp_DHKEA_1.exp σ fr)
@[simp] def Resp_DHKEA_1.kstring (σ : Resp_DHKEA_1.Vars) (fr : Vector Bytes Resp_DHKEA_1.nFresh) : Bytes :=
  h( ⟪ σ.X ^ₜ (Resp_DHKEA_1.exp σ fr), σ.A, σ.B, σ.X, (Resp_DHKEA_1.Y σ fr), (pub "DHKEA") ⟫ )
@[simp] def Resp_DHKEA_1.key (σ : Resp_DHKEA_1.Vars) (fr : Vector Bytes Resp_DHKEA_1.nFresh) : Bytes :=
  second( (Resp_DHKEA_1.kstring σ fr) )
@[simp] def Resp_DHKEA_1.conf (σ : Resp_DHKEA_1.Vars) (fr : Vector Bytes Resp_DHKEA_1.nFresh) : Bytes :=
  h2( ⟪ first( (Resp_DHKEA_1.kstring σ fr) ), σ.X ^ₜ σ.eb, (pub "R"), σ.B, σ.A, (Resp_DHKEA_1.Y σ fr), σ.X, (pub "DHKEA") ⟫ )
@[simp] def Resp_DHKEA_1.confA (σ : Resp_DHKEA_1.Vars) (fr : Vector Bytes Resp_DHKEA_1.nFresh) : Bytes :=
  h2( ⟪ first( (Resp_DHKEA_1.kstring σ fr) ), (Resp_DHKEA_1.KA σ fr) ^ₜ (Resp_DHKEA_1.exp σ fr), (pub "I"), σ.A, σ.B, σ.X, (Resp_DHKEA_1.Y σ fr), (pub "DHKEA") ⟫ )


instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => ltkR l A tr
    | .Pk A p => pkOk A p tr
    | .Init_1 ex A B ea X => ephOk ex tr ∧ ltkR ea A tr ∧ X = gx (hx ex ea) ∧ isPub A = true ∧ isPub B = true ∧
        genI ex A B X (pub "NAXOS_C") tr.erase
    | .Init_DHKEA_1 ex A B ea X => ephOk ex tr ∧ ltkR ea A tr ∧ X = gx (hx ex ea) ∧ isPub A = true ∧ isPub B = true ∧
        genI ex A B X (pub "DHKEA") tr.erase
    | .Ephk s ek => ek = s ∧ s.Invariant tr ∧ s.label tr = ephLabel s
    | .Sessk s k => k.Invariant tr ∧ (∃ x, k = node "second" [node "h" [x]]) ∧
        ∃ j, ActionAt tr.erase j (LAction.user (Action.Accept s k))
    | .Resp_1 ey B A Y X confA key => ∃ eb KA, ephOk ey tr ∧ ltkR eb B tr ∧ pkOk A KA tr ∧ Y = gx (hx ey eb) ∧
        confA = h2(cIN (ksRN X ey eb KA A B) A B X Y) ∧ key = second(ksRN X ey eb KA A B) ∧ key.Invariant tr ∧
        IsNormal sig X ∧ X.Publishable tr ∧ isPub A = true ∧ isPub B = true ∧
        genR ey B A X Y (pub "NAXOS_C") tr.erase
    | .Resp_DHKEA_1 ey B A Y X confA key => ∃ eb ea, ephOk ey tr ∧ ltkR eb B tr ∧ pkOk A (gx ea) tr ∧
        Y = gx (hx ey eb) ∧ confA = h2(cID (ksRD X ey eb A B) (gx ea ^ₜ hx ey eb) A B X Y) ∧
        key = second(ksRD X ey eb A B) ∧ key.Invariant tr ∧ IsNormal sig X ∧ X.Publishable tr ∧
        isPub A = true ∧ isPub B = true ∧ genR ey B A X Y (pub "DHKEA") tr.erase
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A l => exact ltkR_later hle h
    | Pk A p => exact pkOk_later hle h
    | Init_1 ex A B ea X =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨ephOk_later hle h1, ltkR_later hle h2, h3, h4, h5, genI_later he h6⟩
    | Init_DHKEA_1 ex A B ea X =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨ephOk_later hle h1, ltkR_later hle h2, h3, h4, h5, genI_later he h6⟩
    | Ephk s ek =>
      obtain ⟨rfl, h1, h2⟩ := h
      have hwf := Bytes.wellFormed_of_invariant _ _ h1
      exact ⟨rfl, Bytes.Invariant.mono_fast _ _ _ hle h1, by rw [← Bytes.label.mono _ _ _ hle hwf]; exact h2⟩
    | Sessk s k =>
      obtain ⟨hk, hx, j, hj⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, j, actionAt_later he hj⟩
    | Resp_1 ey B A Y X confA key =>
      obtain ⟨eb, ea, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
      exact ⟨eb, ea, ephOk_later hle h1, ltkR_later hle h2, pkOk_later hle h3, h4, h5, h6,
        Bytes.Invariant.mono_fast _ _ _ hle h7, h8, Bytes.Publishable.mono_fast _ _ _ hle h9, h10, h11,
        genR_later he h12⟩
    | Resp_DHKEA_1 ey B A Y X confA key =>
      obtain ⟨eb, ea, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
      exact ⟨eb, ea, ephOk_later hle h1, ltkR_later hle h2, pkOk_later hle h3, h4, h5, h6,
        Bytes.Invariant.mono_fast _ _ _ hle h7, h8, Bytes.Publishable.mono_fast _ _ _ hle h9, h10, h11,
        genR_later he h12⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Accept s k => k.Invariant tr ∧ ∃ sid, acts = [LAction.user (Action.Accept s k), LAction.user (Action.Sid s sid)] ∧
        (sessIN s sid k tr ∨ sessID s sid k tr ∨ sessRN s sid k tr ∨ sessRD s sid k tr)
    | .Sid s sid => (acts = [LAction.user (Action.Sid s sid)] ∧ s = freshAt (tr.length - 1) ∧
          (sidI1 s sid tr ∨ sidR1 s sid tr)) ∨
        ∃ k, acts = [LAction.user (Action.Accept s k), LAction.user (Action.Sid s sid)]
    | .Honest A => acts = [LAction.user (Action.RegKey A), LAction.user (Action.Honest A)]
    | _ => True

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

/-! ## Messages and Diffie-Hellman values (as in `NAXOSeCKProofs`) -/

theorem eh1 (xs : List Bytes) : app sig "h1" xs = node "h1" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem eh2 (xs : List Bytes) : app sig "h2" xs = node "h2" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_reservedAC sig_knownAC rfl (by decide) (by decide)
theorem efirst (xs : List Bytes) : app sig "first" xs = node "first" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem esecond (xs : List Bytes) : app sig "second" xs = node "second" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e
theorem h2_role : AppRoles.role "h2" = some .hash := rfl

theorem key_node (x : Bytes) : second(h(x)) = node "second" [node "h" [x]] := by rw [eh, esecond]

theorem ltk_ne : ∀ {A : Bytes}, ltkUsage A ≠ Usage.nothing := by intro A; simp [ltkUsage, Usage.nothing]

/-- A Diffie-Hellman atom: a fresh value or an application of another symbol. -/
def DA (x : Bytes) : Prop := dhFactors x = [(x, 1)] ∧ x ≠ node "one" []

theorem da_fresh (hbd : BytesDisjoint) {x : Bytes} (h : isFresh x = true) : DA x :=
  ⟨dhFactors_of_none (view_of_fresh hbd h), ne_one_of_view (view_of_fresh hbd h)⟩

theorem da_hx (e l : Bytes) : DA (hx e l) := by
  rw [hx, eh1]; exact ⟨dhFactors_atom_of_not_dh (by decide), node_ne_one_of (by decide)⟩

theorem hx_inj {e l e' l' : Bytes} (h : hx e l = hx e' l') : e = e' ∧ l = l' := by
  rw [hx, hx, eh1, eh1] at h
  have h' := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h'
  have := tuple_inj_of_free pair_free (by simp) h'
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

/-- `(g^a)^b = (g^b)^a`. -/
theorem dh_comm (hbd : BytesDisjoint) {a b : Bytes} (ha : DA a) (hb : DA b) : gx a ^ₜ b = gx b ^ₜ a := by
  rw [dhe hbd ha hb, dhe hbd hb ha, mkMult_comm]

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
  have := tuple_corruptAC sig_knownAC rfl h.1
  exact ⟨this e (by simp), this l (by simp)⟩

theorem hx_Invariant {e l : Bytes} {tr : ProofTrace} (he : e.Invariant tr) (hl : l.Invariant tr) :
    (hx e l).Invariant tr := by
  rw [hx, eh1]
  refine (node_Invariant _ _ _).2 ⟨?_, by rw [shape_h1]; trivial⟩
  simp only [List.mem_singleton, forall_eq]
  exact tuple_InvariantAC sig_knownAC rfl (by simp) (by simp [he, hl])

theorem gx_publishable (hbd : BytesDisjoint) {z : Bytes} {tr : ProofTrace} (hz : DA z) (hzi : z.Invariant tr) :
    (gx z).Publishable tr := by
  rw [gxe hbd hz]
  exact exp_atom_publishable (pub_publishable "g" tr) hzi hz.1

theorem exp_Inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (a ^ₜ b).Invariant tr := by
  rw [ex]; exact mkExp_Invariant ha hb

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

theorem hash_Invariant {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (node "h" [x]).Invariant tr :=
  (node_Invariant "h" [x] tr).2 ⟨by simpa using hx, by rw [shape_hash_eq]; intro h; exact h.elim⟩

theorem hash_label (x : Bytes) (tr : ProofTrace) :
    (node "h" [x]).label tr = ((Label.ofProp (AppPreds.commit (x.usage tr))).join (x.label tr)).join
      (revLabel (node "second" [node "h" [x]])) := by
  rw [node_label]
  unfold labelRule
  rw [if_neg (by decide)]
  rfl

/-- The key `second(h(x))` and `first(h(x))` have a well-formed invariant from `x`'s. -/
theorem key_Invariant {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (second(h(x))).Invariant tr := by
  rw [key_node]; exact gen_Invariant (.inr rfl) (hash_Invariant hx)

theorem first_Invariant {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (first(h(x))).Invariant tr := by
  rw [eh, efirst]; exact gen_Invariant (.inl rfl) (hash_Invariant hx)

/-- An honest confirmation is publishable. -/
theorem h2_publishable {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) (hc : honestConf x tr.erase) :
    (h2(x)).Publishable tr := by
  rw [eh2]; exact uhash_publishable h2_role (by decide) hx rfl ⟨rfl, hc⟩

/-- A received confirmation: an honest one, or its arguments were publishable. -/
theorem h2_conf {x : Bytes} {tr : ProofTrace} (h : (h2(x)).Publishable tr) : confOk x tr := by
  rw [eh2] at h
  exact (uhash_inv h2_role (by decide) h rfl).imp id (fun h => h.2)

theorem tp {xs : List Bytes} {tr : ProofTrace} (hne : xs ≠ []) (h : ∀ a ∈ xs, a.Invariant tr) :
    (tuple sig xs).Invariant tr := tuple_InvariantAC sig_knownAC rfl hne h

/-! ### Normal values -/

theorem nPub (s : String) : IsNormal sig (pub s) := IsNormal.pub _ (isPub_pub s)

theorem nApp1 {f : String} {a : Bytes} (ha : IsNormal sig a) (h : sig.hasSym f 1 = true) :
    IsNormal sig (app sig f [a]) := IsNormal.app f [a] h (by simp [ha])

theorem nApp2 {f : String} {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) (h : sig.hasSym f 2 = true) :
    IsNormal sig (app sig f [a, b]) := IsNormal.app f [a, b] h (by simp [ha, hb])

theorem nTupC {a b : Bytes} {r : List Bytes} (ha : IsNormal sig a) (hr : IsNormal sig (tuple sig (b :: r))) :
    IsNormal sig (tuple sig (a :: b :: r)) := nApp2 (f := "pair") ha hr (by decide)

theorem nT2 {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) : IsNormal sig ⟪a, b⟫ := nTupC ha hb

theorem nExp {a e : Bytes} (ha : IsNormal sig a) (he : IsNormal sig e) : IsNormal sig (a ^ₜ e) :=
  nApp2 ha he (by decide)
theorem nUnion {a b : Bytes} (ha : IsNormal sig a) (hb : IsNormal sig b) : IsNormal sig add(a, b) :=
  nApp2 ha hb (by decide)
theorem nH {x : Bytes} (hx : IsNormal sig x) : IsNormal sig h(x) := nApp1 hx (by decide)
theorem nH1 {x : Bytes} (hx : IsNormal sig x) : IsNormal sig h1(x) := nApp1 hx (by decide)
theorem nH2 {x : Bytes} (hx : IsNormal sig x) : IsNormal sig h2(x) := nApp1 hx (by decide)
theorem nFirst {x : Bytes} (hx : IsNormal sig x) : IsNormal sig first(x) := nApp1 hx (by decide)
theorem nHx {e l : Bytes} (he : isFresh e = true) (hl : isFresh l = true) : IsNormal sig (hx e l) :=
  nH1 (nT2 (IsNormal.fresh _ he) (IsNormal.fresh _ hl))
theorem nG {x : Bytes} (hx : IsNormal sig x) : IsNormal sig (gx x) := nExp (nPub _) hx

theorem nCom2 {X Y : Bytes} (hX : IsNormal sig X) (hY : IsNormal sig Y) : IsNormal sig (com2 X Y) :=
  nUnion (nT2 (nPub _) hX) (nT2 (nPub _) hY)

theorem nCom3 {X Y A c : Bytes} (hX : IsNormal sig X) (hY : IsNormal sig Y) (hA : isPub A = true)
    (hc : IsNormal sig c) : IsNormal sig (com3 X Y A c) :=
  nUnion (nCom2 hX hY) (nT2 (nPub _) (nT2 (IsNormal.pub _ hA) hc))

theorem nRest {A c : Bytes} (hA : isPub A = true) (hc : IsNormal sig c) : IsNormal sig ⟪pub "3", ⟪A, c⟫⟫ :=
  nT2 (nPub _) (nT2 (IsNormal.pub _ hA) hc)

/-- A tuple of normal values is normal. -/
theorem nTuple : ∀ {xs : List Bytes}, xs ≠ [] → (∀ a ∈ xs, IsNormal sig a) → IsNormal sig (tuple sig xs)
  | [], hne, _ => absurd rfl hne
  | [x], _, h => h x (by simp)
  | x :: y :: r, _, h => nTupC (h x (by simp)) (nTuple (by simp) (fun a ha => h a (by simp [ha])))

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

/-- A fresh value well-formed on a trace was generated before its end. -/
theorem fresh_pos {e : Bytes} {tr : ProofTrace} (he : e.Invariant tr) {t : Nat} (ht : e = freshAt t) :
    t < tr.length := by
  subst ht
  exact freshAt_wellFormed (Bytes.wellFormed_of_invariant _ _ he)


/-! ## The rules keep the invariant -/

abbrev noL : (Bytes → Label) × Usage := (fun _ => Label.pub, Usage.nothing)

theorem genk_ok (hbd : BytesDisjoint) :
    RuleInvF generate_ltk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  have h0 := hfr 0 (by decide)
  have p0 := hpos 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, generate_ltk, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  have hk : keyReg σ.A fr[0] tr'.erase :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [generate_ltk]; try rfl),
      p0.2.trans (congrArg freshAt (by simp [generate_ltk]))⟩
  have hl : ltkR fr[0] σ.A tr' := ⟨p0.1, lift3 hle h0, hk⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [generate_ltk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hl
    · exact .inl ⟨fr[0], rfl, hl⟩
  · intro m hm
    simp only [generate_ltk, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd (da_fresh hbd p0.1) hl.2.1.1⟩

/-- An initiator's first step (`Init_NAXOS_1`, `Init_DHKEA_1`). -/
theorem init1_common (hbd : BytesDisjoint) {tr tr' : ProofTrace} (hle : tr ≤ tr') {ex A ea : Bytes}
    (he : ephOk ex tr) (hl : ltkR ea A tr) : (gx (hx ex ea)).Publishable tr' :=
  gx_publishable hbd (da_hx _ _) (hx_Invariant (lift3 hle he.2).1 (ltkR_later hle hl).2.1.1)

theorem in1_ok (hbd : BytesDisjoint) : RuleInvF Init_NAXOS_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨hA, -, hB⟩ := hwf
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ea))) (by simp [Init_NAXOS_1])
  simp only [Prem.fact, stateInv_user] at hp
  have he : ephOk fr[0] tr := ⟨(hpos 0 (by decide)).1, hfr 0 (by decide)⟩
  have hpos0 : fr[0] = freshAt (tr.length - 1) := by simpa [Init_NAXOS_1, Init_DHKEA_1, Resp_NAXOS_1, Resp_DHKEA_1] using (hpos 0 (by decide)).2
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_NAXOS_1, List.mem_singleton] at ha
    subst ha
    exact .inl ⟨rfl, hpos0, .inl ⟨σ.A, σ.B, σ.ea, _, rfl, he, hp⟩⟩
  have hj : ActionAt tr'.erase tr.length (LAction.user (Action.Sid fr[0] ⟪σ.A, σ.B, ⟪pub "1", gx (hx fr[0] σ.ea)⟫,
      pub "Init", _⟫)) := actionAt_of_loggedAt hlog (by simp only [Init_NAXOS_1, List.mem_singleton]; rfl)
  have htl : tr.length - 1 + 1 = tr.length := by have := fresh_pos he.2.1 hpos0; omega
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_NAXOS_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨ephOk_later hle he, ltkR_later hle hp, rfl, hA, hB, ⟨tr.length - 1, hpos0, by rw [htl]; exact hj⟩⟩
    · exact ⟨rfl, (lift3 hle he.2).1, (lift3 hle he.2).2.1⟩
  · intro m hm
    simp only [Init_NAXOS_1, List.mem_singleton] at hm
    subst hm
    exact init1_common hbd hle he hp⟩

theorem id1_ok (hbd : BytesDisjoint) : RuleInvF Init_DHKEA_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨hA, -, hB⟩ := hwf
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ea))) (by simp [Init_DHKEA_1])
  simp only [Prem.fact, stateInv_user] at hp
  have he : ephOk fr[0] tr := ⟨(hpos 0 (by decide)).1, hfr 0 (by decide)⟩
  have hpos0 : fr[0] = freshAt (tr.length - 1) := by simpa [Init_NAXOS_1, Init_DHKEA_1, Resp_NAXOS_1, Resp_DHKEA_1] using (hpos 0 (by decide)).2
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_DHKEA_1, List.mem_singleton] at ha
    subst ha
    exact .inl ⟨rfl, hpos0, .inl ⟨σ.A, σ.B, σ.ea, _, rfl, he, hp⟩⟩
  have hj : ActionAt tr'.erase tr.length (LAction.user (Action.Sid fr[0] ⟪σ.A, σ.B, ⟪pub "1", gx (hx fr[0] σ.ea)⟫,
      pub "Init", _⟫)) := actionAt_of_loggedAt hlog (by simp only [Init_DHKEA_1, List.mem_singleton]; rfl)
  have htl : tr.length - 1 + 1 = tr.length := by have := fresh_pos he.2.1 hpos0; omega
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_DHKEA_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨ephOk_later hle he, ltkR_later hle hp, rfl, hA, hB, ⟨tr.length - 1, hpos0, by rw [htl]; exact hj⟩⟩
    · exact ⟨rfl, (lift3 hle he.2).1, (lift3 hle he.2).2.1⟩
  · intro m hm
    simp only [Init_DHKEA_1, List.mem_singleton] at hm
    subst hm
    exact init1_common hbd hle he hp⟩


/-! ### Normal messages and invariants of the `kstring`s -/

theorem nKsIN {Y ex ea KB A B : Bytes} (hY : IsNormal sig Y) (hex : isFresh ex = true) (hea : isFresh ea = true)
    (hKB : IsNormal sig KB) (hA : isPub A = true) (hB : isPub B = true) : IsNormal sig (ksIN Y ex ea KB A B) :=
  nH (nTuple (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨nExp hY (IsNormal.fresh _ hea), nExp hKB (nHx hex hea), nExp hY (nHx hex hea),
      IsNormal.pub _ hA, IsNormal.pub _ hB, nG (nHx hex hea), hY, nPub _⟩))

theorem nKsRN {X ey eb KA A B : Bytes} (hX : IsNormal sig X) (hey : isFresh ey = true) (heb : isFresh eb = true)
    (hKA : IsNormal sig KA) (hA : isPub A = true) (hB : isPub B = true) : IsNormal sig (ksRN X ey eb KA A B) :=
  nH (nTuple (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨nExp hKA (nHx hey heb), nExp hX (IsNormal.fresh _ heb), nExp hX (nHx hey heb),
      IsNormal.pub _ hA, IsNormal.pub _ hB, hX, nG (nHx hey heb), nPub _⟩))

theorem nKsID {Y ex ea A B : Bytes} (hY : IsNormal sig Y) (hex : isFresh ex = true) (hea : isFresh ea = true)
    (hA : isPub A = true) (hB : isPub B = true) : IsNormal sig (ksID Y ex ea A B) :=
  nH (nTuple (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨nExp hY (nHx hex hea), IsNormal.pub _ hA, IsNormal.pub _ hB, nG (nHx hex hea), hY, nPub _⟩))

theorem nKsRD {X ey eb A B : Bytes} (hX : IsNormal sig X) (hey : isFresh ey = true) (heb : isFresh eb = true)
    (hA : isPub A = true) (hB : isPub B = true) : IsNormal sig (ksRD X ey eb A B) :=
  nH (nTuple (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨nExp hX (nHx hey heb), IsNormal.pub _ hA, IsNormal.pub _ hB, hX, nG (nHx hey heb), nPub _⟩))

theorem nCIN {ks A B X Y : Bytes} (hks : IsNormal sig ks) (hA : isPub A = true) (hB : isPub B = true)
    (hX : IsNormal sig X) (hY : IsNormal sig Y) : IsNormal sig h2(cIN ks A B X Y) :=
  nH2 (nTuple (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨nFirst hks, nPub _, IsNormal.pub _ hA, IsNormal.pub _ hB, hX, hY, nPub _⟩))

theorem nCID {ks d A B X Y : Bytes} (hks : IsNormal sig ks) (hd : IsNormal sig d) (hA : isPub A = true)
    (hB : isPub B = true) (hX : IsNormal sig X) (hY : IsNormal sig Y) : IsNormal sig h2(cID ks d A B X Y) :=
  nH2 (nTuple (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨nFirst hks, hd, nPub _, IsNormal.pub _ hA, IsNormal.pub _ hB, hX, hY, nPub _⟩))

/-- The invariant of a confirmation's arguments, from that of `kstring = h(x)`. -/
theorem cIN_Inv {x A B X Y : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) (hA : isPub A = true)
    (hB : isPub B = true) (hX : X.Invariant tr) (hY : Y.Invariant tr) : (cIN h(x) A B X Y).Invariant tr :=
  tp (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨first_Invariant hx, (pub_publishable _ _).1, (isPub_publishable hA tr).1, (isPub_publishable hB tr).1,
      hX, hY, (pub_publishable _ _).1⟩)

theorem cRN_Inv {x A B X Y : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) (hA : isPub A = true)
    (hB : isPub B = true) (hX : X.Invariant tr) (hY : Y.Invariant tr) : (cRN h(x) A B X Y).Invariant tr :=
  tp (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨first_Invariant hx, (pub_publishable _ _).1, (isPub_publishable hB tr).1, (isPub_publishable hA tr).1,
      hY, hX, (pub_publishable _ _).1⟩)

theorem cID_Inv {x d A B X Y : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) (hd : d.Invariant tr)
    (hA : isPub A = true) (hB : isPub B = true) (hX : X.Invariant tr) (hY : Y.Invariant tr) :
    (cID h(x) d A B X Y).Invariant tr :=
  tp (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨first_Invariant hx, hd, (pub_publishable _ _).1, (isPub_publishable hA tr).1,
      (isPub_publishable hB tr).1, hX, hY, (pub_publishable _ _).1⟩)

theorem cRD_Inv {x d A B X Y : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) (hd : d.Invariant tr)
    (hA : isPub A = true) (hB : isPub B = true) (hX : X.Invariant tr) (hY : Y.Invariant tr) :
    (cRD h(x) d A B X Y).Invariant tr :=
  tp (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨first_Invariant hx, hd, (pub_publishable _ _).1, (isPub_publishable hB tr).1,
      (isPub_publishable hA tr).1, hY, hX, (pub_publishable _ _).1⟩)

/-- A registered public key has the invariant. -/
theorem pkOk_inv (hbd : BytesDisjoint) {A p : Bytes} {tr : ProofTrace} (h : pkOk A p tr) : p.Invariant tr := by
  rcases h with ⟨l, rfl, hl⟩ | ⟨hp, -⟩
  · exact (gx_publishable hbd (da_fresh hbd hl.1) hl.2.1.1).1
  · exact hp.1

/-! ### The initiators' second steps -/

theorem in2_ok (hbd : BytesDisjoint) : RuleInvF Init_NAXOS_2 (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨hexf, hA, hB, heaf, hXn, hKBn, hYn⟩ := hwf
  simp only [Init_NAXOS_2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨⟨he, hla, hX, -, -, hgen⟩, hpk, hin⟩ := hprems
  rw [hX] at hgen
  have hin' := tuple_args_publishableAC sig_knownAC rfl hin (by simp)
  have hY : σ.Y.Publishable tr := hin' _ (by simp)
  have hcB := hin' (Init_NAXOS_2.confB σ fr) (by simp)
  have e1 : Init_NAXOS_2.kstring σ fr = ksIN σ.Y σ.ex σ.ea σ.KB σ.A σ.B := by
    simp only [Init_NAXOS_2.kstring, Init_NAXOS_2.exp, hX]; rfl
  have e1' := e1
  try simp only [Init_NAXOS_2.exp, Init_NAXOS_2.kstring, Init_NAXOS_2.key, Init_NAXOS_2.conf, Init_NAXOS_2.confB] at e1'
  have eConf : Init_NAXOS_2.conf σ fr = h2(cIN (ksIN σ.Y σ.ex σ.ea σ.KB σ.A σ.B) σ.A σ.B (gx (hx σ.ex σ.ea)) σ.Y) := by
    simp only [Init_NAXOS_2.conf, e1, hX]; rfl
  have eConf' := eConf
  try simp only [Init_NAXOS_2.exp, Init_NAXOS_2.kstring, Init_NAXOS_2.key, Init_NAXOS_2.conf, Init_NAXOS_2.confB] at eConf'
  have eConfB : Init_NAXOS_2.confB σ fr =
      h2(cRN (ksIN σ.Y σ.ex σ.ea σ.KB σ.A σ.B) σ.A σ.B (gx (hx σ.ex σ.ea)) σ.Y) := by
    simp only [Init_NAXOS_2.confB, e1, hX]; rfl
  have eConfB' := eConfB
  try simp only [Init_NAXOS_2.exp, Init_NAXOS_2.kstring, Init_NAXOS_2.key, Init_NAXOS_2.conf, Init_NAXOS_2.confB] at eConfB'
  have eKey : Init_NAXOS_2.key σ fr = second(ksIN σ.Y σ.ex σ.ea σ.KB σ.A σ.B) := by
    simp only [Init_NAXOS_2.key, e1]
  have eKey' := eKey
  try simp only [Init_NAXOS_2.exp, Init_NAXOS_2.kstring, Init_NAXOS_2.key, Init_NAXOS_2.conf, Init_NAXOS_2.confB] at eKey'
  have hxi := hx_Invariant he.2.1 hla.2.1.1
  have hgx := gx_publishable hbd (da_hx σ.ex σ.ea) hxi
  have hKBi := pkOk_inv hbd hpk
  have hxI : (⟪σ.Y ^ₜ σ.ea, σ.KB ^ₜ hx σ.ex σ.ea, σ.Y ^ₜ hx σ.ex σ.ea, σ.A, σ.B, gx (hx σ.ex σ.ea), σ.Y,
      pub "NAXOS_C"⟫ : Bytes).Invariant tr := tp (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨exp_Inv hY.1 hla.2.1.1, exp_Inv hKBi hxi, exp_Inv hY.1 hxi, (isPub_publishable hA tr).1,
      (isPub_publishable hB tr).1, hgx.1, hY.1, (pub_publishable _ _).1⟩)
  have hk : (second(ksIN σ.Y σ.ex σ.ea σ.KB σ.A σ.B)).Invariant tr := key_Invariant hxI
  have hmac : confOk (cRN (ksIN σ.Y σ.ex σ.ea σ.KB σ.A σ.B) σ.A σ.B (gx (hx σ.ex σ.ea)) σ.Y) tr := by
    (first | rw [eConfB] at hcB | rw [eConfB'] at hcB); exact h2_conf hcB
  have hnc : IsNormal sig h2(cIN (ksIN σ.Y σ.ex σ.ea σ.KB σ.A σ.B) σ.A σ.B (gx (hx σ.ex σ.ea)) σ.Y) :=
    nCIN (nKsIN hYn hexf heaf hKBn hA hB) hA hB (nG (nHx hexf heaf)) hYn
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_NAXOS_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨by (first | rw [eKey] | rw [eKey']); exact hk, _, rfl, .inl ⟨σ.A, σ.B, σ.ea, σ.KB, σ.Y, ?_, eKey, he, hla, hpk, hA, hB, hYn, hY,
        hmac, hnc, hgen⟩⟩
      (first | rw [eConf, hX] | rw [eConf', hX]); rfl
    · exact .inr ⟨_, rfl⟩
  have hj : ActionAt tr'.erase tr.length (LAction.user (Action.Sid σ.ex ⟪σ.A, σ.B, add(add(⟪pub "1", σ.X⟫,
      ⟪pub "2", σ.Y⟫), ⟪pub "3", ⟪σ.A, Init_NAXOS_2.conf σ fr⟫⟫), pub "Init", pub "NAXOS_C"⟫)) :=
    actionAt_of_loggedAt hlog (by simp [Init_NAXOS_2]; try rfl)
  have hacc : ActionAt tr'.erase tr.length (LAction.user (Action.Accept σ.ex (Init_NAXOS_2.key σ fr))) :=
    actionAt_of_loggedAt hlog (by simp [Init_NAXOS_2]; try rfl)
  (first | rw [eConf, hX] at hj | rw [eConf', hX] at hj)
  (first | rw [eKey] at hacc | rw [eKey'] at hacc)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_NAXOS_2, List.mem_singleton] at hc
    subst hc
    (first | rw [eKey] | rw [eKey'])
    exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, key_node _⟩, _, hacc⟩
  · intro m hm
    simp only [Init_NAXOS_2, List.mem_singleton] at hm
    subst hm
    (first | rw [eConf] | rw [eConf'])
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hA tr', h2_publishable (cIN_Inv (Bytes.Invariant.mono_fast _ _ _ hle hxI) hA hB
      (Bytes.Publishable.mono_fast _ _ _ hle hgx).1 (Bytes.Publishable.mono_fast _ _ _ hle hY).1)
      (.inr (.inr ⟨_, _, _, _, _, _, _, hj⟩))⟩⟩

theorem id2_ok (hbd : BytesDisjoint) : RuleInvF Init_DHKEA_2 (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨hexf, hA, hB, heaf, hXn, hebf, hYn⟩ := hwf
  simp only [Init_DHKEA_2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨⟨he, hla, hX, -, -, hgen⟩, hpk, hin⟩ := hprems
  rw [hX] at hgen
  have hin' := tuple_args_publishableAC sig_knownAC rfl hin (by simp)
  have hY : σ.Y.Publishable tr := hin' _ (by simp)
  have hcB := hin' (Init_DHKEA_2.confB σ fr) (by simp)
  have e1 : Init_DHKEA_2.kstring σ fr = ksID σ.Y σ.ex σ.ea σ.A σ.B := by
    simp only [Init_DHKEA_2.kstring, Init_DHKEA_2.exp, hX]; rfl
  have e1' := e1
  try simp only [Init_DHKEA_2.KB, Init_DHKEA_2.exp, Init_DHKEA_2.kstring, Init_DHKEA_2.key, Init_DHKEA_2.conf, Init_DHKEA_2.confB] at e1'
  have eConf : Init_DHKEA_2.conf σ fr =
      h2(cID (ksID σ.Y σ.ex σ.ea σ.A σ.B) (σ.Y ^ₜ σ.ea) σ.A σ.B (gx (hx σ.ex σ.ea)) σ.Y) := by
    simp only [Init_DHKEA_2.conf, e1, hX]; rfl
  have eConf' := eConf
  try simp only [Init_DHKEA_2.KB, Init_DHKEA_2.exp, Init_DHKEA_2.kstring, Init_DHKEA_2.key, Init_DHKEA_2.conf, Init_DHKEA_2.confB] at eConf'
  have eConfB : Init_DHKEA_2.confB σ fr =
      h2(cRD (ksID σ.Y σ.ex σ.ea σ.A σ.B) (gx σ.eb ^ₜ hx σ.ex σ.ea) σ.A σ.B (gx (hx σ.ex σ.ea)) σ.Y) := by
    simp only [Init_DHKEA_2.confB, Init_DHKEA_2.KB, Init_DHKEA_2.exp, e1, hX]; rfl
  have eConfB' := eConfB
  try simp only [Init_DHKEA_2.KB, Init_DHKEA_2.exp, Init_DHKEA_2.kstring, Init_DHKEA_2.key, Init_DHKEA_2.conf, Init_DHKEA_2.confB] at eConfB'
  have eKey : Init_DHKEA_2.key σ fr = second(ksID σ.Y σ.ex σ.ea σ.A σ.B) := by
    simp only [Init_DHKEA_2.key, e1]
  have eKey' := eKey
  try simp only [Init_DHKEA_2.KB, Init_DHKEA_2.exp, Init_DHKEA_2.kstring, Init_DHKEA_2.key, Init_DHKEA_2.conf, Init_DHKEA_2.confB] at eKey'
  have hxi := hx_Invariant he.2.1 hla.2.1.1
  have hgx := gx_publishable hbd (da_hx σ.ex σ.ea) hxi
  have hxI : (⟪σ.Y ^ₜ hx σ.ex σ.ea, σ.A, σ.B, gx (hx σ.ex σ.ea), σ.Y, pub "DHKEA"⟫ : Bytes).Invariant tr :=
    tp (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨exp_Inv hY.1 hxi, (isPub_publishable hA tr).1, (isPub_publishable hB tr).1, hgx.1, hY.1,
        (pub_publishable _ _).1⟩)
  have hk : (second(ksID σ.Y σ.ex σ.ea σ.A σ.B)).Invariant tr := key_Invariant hxI
  have hmac : confOk (cRD (ksID σ.Y σ.ex σ.ea σ.A σ.B) (gx σ.eb ^ₜ hx σ.ex σ.ea) σ.A σ.B (gx (hx σ.ex σ.ea)) σ.Y) tr := by
    (first | rw [eConfB] at hcB | rw [eConfB'] at hcB); exact h2_conf hcB
  have hnc : IsNormal sig h2(cID (ksID σ.Y σ.ex σ.ea σ.A σ.B) (σ.Y ^ₜ σ.ea) σ.A σ.B (gx (hx σ.ex σ.ea)) σ.Y) :=
    nCID (nKsID hYn hexf heaf hA hB) (nExp hYn (IsNormal.fresh _ heaf)) hA hB (nG (nHx hexf heaf)) hYn
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_DHKEA_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨by (first | rw [eKey] | rw [eKey']); exact hk, _, rfl, .inr (.inl ⟨σ.A, σ.B, σ.ea, σ.eb, σ.Y, ?_, eKey, he, hla, hpk, hA, hB,
        hYn, hY, hmac, hnc, hgen⟩)⟩
      (first | rw [eConf, hX] | rw [eConf', hX]); rfl
    · exact .inr ⟨_, rfl⟩
  have hj : ActionAt tr'.erase tr.length (LAction.user (Action.Sid σ.ex ⟪σ.A, σ.B, add(add(⟪pub "1", σ.X⟫,
      ⟪pub "2", σ.Y⟫), ⟪pub "3", ⟪σ.A, Init_DHKEA_2.conf σ fr⟫⟫), pub "Init", pub "DHKEA"⟫)) :=
    actionAt_of_loggedAt hlog (by simp [Init_DHKEA_2]; try rfl)
  have hacc : ActionAt tr'.erase tr.length (LAction.user (Action.Accept σ.ex (Init_DHKEA_2.key σ fr))) :=
    actionAt_of_loggedAt hlog (by simp [Init_DHKEA_2]; try rfl)
  (first | rw [eConf, hX] at hj | rw [eConf', hX] at hj)
  (first | rw [eKey] at hacc | rw [eKey'] at hacc)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_DHKEA_2, List.mem_singleton] at hc
    subst hc
    (first | rw [eKey] | rw [eKey'])
    exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, key_node _⟩, _, hacc⟩
  · intro m hm
    simp only [Init_DHKEA_2, List.mem_singleton] at hm
    subst hm
    (first | rw [eConf] | rw [eConf'])
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hA tr', h2_publishable (cID_Inv (Bytes.Invariant.mono_fast _ _ _ hle hxI)
      (exp_Inv (Bytes.Publishable.mono_fast _ _ _ hle hY).1 (ltkR_later hle hla).2.1.1) hA hB
      (Bytes.Publishable.mono_fast _ _ _ hle hgx).1 (Bytes.Publishable.mono_fast _ _ _ hle hY).1)
      (.inr (.inr ⟨_, _, _, _, _, _, _, hj⟩))⟩⟩

/-! ### The responders' steps -/

theorem rn1_ok (hbd : BytesDisjoint) : RuleInvF Resp_NAXOS_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨hB, hebf, hA, hKAn, hXn⟩ := hwf
  simp only [Resp_NAXOS_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨hlb, hpk, hX⟩ := hprems
  have he : ephOk fr[0] tr := ⟨(hpos 0 (by decide)).1, hfr 0 (by decide)⟩
  have hpos0 : fr[0] = freshAt (tr.length - 1) := by
    simpa [Init_NAXOS_1, Init_DHKEA_1, Resp_NAXOS_1, Resp_DHKEA_1] using (hpos 0 (by decide)).2
  have e1 : Resp_NAXOS_1.kstring σ fr = ksRN σ.X fr[0] σ.eb σ.KA σ.A σ.B := by
    simp only [Resp_NAXOS_1.kstring, Resp_NAXOS_1.exp, Resp_NAXOS_1.Y, Resp_NAXOS_1.ey]; rfl
  have e1' := e1
  try simp only [Resp_NAXOS_1.exp, Resp_NAXOS_1.Y, Resp_NAXOS_1.kstring, Resp_NAXOS_1.key, Resp_NAXOS_1.conf, Resp_NAXOS_1.confA] at e1'
  have eConf : Resp_NAXOS_1.conf σ fr = h2(cRN (ksRN σ.X fr[0] σ.eb σ.KA σ.A σ.B) σ.A σ.B σ.X (gx (hx fr[0] σ.eb))) := by
    simp only [Resp_NAXOS_1.conf, e1]; rfl
  have eConf' := eConf
  try simp only [Resp_NAXOS_1.exp, Resp_NAXOS_1.Y, Resp_NAXOS_1.kstring, Resp_NAXOS_1.key, Resp_NAXOS_1.conf, Resp_NAXOS_1.confA] at eConf'
  have eConfA : Resp_NAXOS_1.confA σ fr = h2(cIN (ksRN σ.X fr[0] σ.eb σ.KA σ.A σ.B) σ.A σ.B σ.X (gx (hx fr[0] σ.eb))) := by
    simp only [Resp_NAXOS_1.confA, e1]; rfl
  have eConfA' := eConfA
  try simp only [Resp_NAXOS_1.exp, Resp_NAXOS_1.Y, Resp_NAXOS_1.kstring, Resp_NAXOS_1.key, Resp_NAXOS_1.conf, Resp_NAXOS_1.confA] at eConfA'
  have eKey : Resp_NAXOS_1.key σ fr = second(ksRN σ.X fr[0] σ.eb σ.KA σ.A σ.B) := by
    simp only [Resp_NAXOS_1.key, e1]
  have eKey' := eKey
  try simp only [Resp_NAXOS_1.exp, Resp_NAXOS_1.Y, Resp_NAXOS_1.kstring, Resp_NAXOS_1.key, Resp_NAXOS_1.conf, Resp_NAXOS_1.confA] at eKey'
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_NAXOS_1, List.mem_singleton] at ha
    subst ha
    exact .inl ⟨rfl, hpos0, .inr ⟨σ.B, σ.A, σ.eb, σ.X, _, rfl, he, hlb, hXn, hA⟩⟩
  have hj : ActionAt tr'.erase tr.length (LAction.user (Action.Sid fr[0] ⟪σ.B, σ.A, add(⟪pub "1", σ.X⟫,
      ⟪pub "2", gx (hx fr[0] σ.eb)⟫), pub "Respo", pub "NAXOS_C"⟫)) :=
    actionAt_of_loggedAt hlog (by simp only [Resp_NAXOS_1, List.mem_singleton]; rfl)
  have htl : tr.length - 1 + 1 = tr.length := by have := fresh_pos he.2.1 hpos0; omega
  have he' := ephOk_later hle he
  have hlb' := ltkR_later hle hlb
  have hla' := pkOk_later hle hpk
  have hX' := Bytes.Publishable.mono_fast _ _ _ hle hX
  have hyi := hx_Invariant he'.2.1 hlb'.2.1.1
  have hgy := gx_publishable hbd (da_hx fr[0] σ.eb) hyi
  have hKAi := pkOk_inv hbd hla'
  have hxR : (⟪σ.KA ^ₜ hx fr[0] σ.eb, σ.X ^ₜ σ.eb, σ.X ^ₜ hx fr[0] σ.eb, σ.A, σ.B, σ.X, gx (hx fr[0] σ.eb),
      pub "NAXOS_C"⟫ : Bytes).Invariant tr' := tp (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨exp_Inv hKAi hyi, exp_Inv hX'.1 hlb'.2.1.1, exp_Inv hX'.1 hyi, (isPub_publishable hA tr').1,
      (isPub_publishable hB tr').1, hX'.1, hgy.1, (pub_publishable _ _).1⟩)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_NAXOS_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨σ.eb, σ.KA, he', hlb', hla', rfl, eConfA, eKey, by (first | rw [eKey] | rw [eKey']); exact key_Invariant hxR, hXn, hX', hA, hB,
        ⟨tr.length - 1, hpos0, by rw [htl]; exact hj⟩⟩
    · exact ⟨rfl, he'.2.1, he'.2.2.1⟩
  · intro m hm
    simp only [Resp_NAXOS_1, List.mem_singleton] at hm
    subst hm
    (first | rw [eConf] | rw [eConf'])
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hB tr', hgy, h2_publishable (cRN_Inv hxR hA hB hX'.1 hgy.1)
      (.inl ⟨_, _, _, _, _, _, hj, _, rfl⟩)⟩⟩

theorem rd1_ok (hbd : BytesDisjoint) : RuleInvF Resp_DHKEA_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  obtain ⟨hB, hebf, hA, hlkf, hXn⟩ := hwf
  simp only [Resp_DHKEA_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨hlb, hla, hX⟩ := hprems
  have he : ephOk fr[0] tr := ⟨(hpos 0 (by decide)).1, hfr 0 (by decide)⟩
  have hpos0 : fr[0] = freshAt (tr.length - 1) := by
    simpa [Init_NAXOS_1, Init_DHKEA_1, Resp_NAXOS_1, Resp_DHKEA_1] using (hpos 0 (by decide)).2
  have e1 : Resp_DHKEA_1.kstring σ fr = ksRD σ.X fr[0] σ.eb σ.A σ.B := by
    simp only [Resp_DHKEA_1.kstring, Resp_DHKEA_1.exp, Resp_DHKEA_1.Y, Resp_DHKEA_1.ey]; rfl
  have e1' := e1
  try simp only [Resp_DHKEA_1.KA, Resp_DHKEA_1.exp, Resp_DHKEA_1.Y, Resp_DHKEA_1.kstring, Resp_DHKEA_1.key, Resp_DHKEA_1.conf, Resp_DHKEA_1.confA] at e1'
  have eConf : Resp_DHKEA_1.conf σ fr =
      h2(cRD (ksRD σ.X fr[0] σ.eb σ.A σ.B) (σ.X ^ₜ σ.eb) σ.A σ.B σ.X (gx (hx fr[0] σ.eb))) := by
    simp only [Resp_DHKEA_1.conf, e1]; rfl
  have eConf' := eConf
  try simp only [Resp_DHKEA_1.KA, Resp_DHKEA_1.exp, Resp_DHKEA_1.Y, Resp_DHKEA_1.kstring, Resp_DHKEA_1.key, Resp_DHKEA_1.conf, Resp_DHKEA_1.confA] at eConf'
  have eConfA : Resp_DHKEA_1.confA σ fr =
      h2(cID (ksRD σ.X fr[0] σ.eb σ.A σ.B) (gx σ.lkI ^ₜ hx fr[0] σ.eb) σ.A σ.B σ.X (gx (hx fr[0] σ.eb))) := by
    simp only [Resp_DHKEA_1.confA, Resp_DHKEA_1.KA, Resp_DHKEA_1.exp, e1]; rfl
  have eConfA' := eConfA
  try simp only [Resp_DHKEA_1.KA, Resp_DHKEA_1.exp, Resp_DHKEA_1.Y, Resp_DHKEA_1.kstring, Resp_DHKEA_1.key, Resp_DHKEA_1.conf, Resp_DHKEA_1.confA] at eConfA'
  have eKey : Resp_DHKEA_1.key σ fr = second(ksRD σ.X fr[0] σ.eb σ.A σ.B) := by
    simp only [Resp_DHKEA_1.key, e1]
  have eKey' := eKey
  try simp only [Resp_DHKEA_1.KA, Resp_DHKEA_1.exp, Resp_DHKEA_1.Y, Resp_DHKEA_1.kstring, Resp_DHKEA_1.key, Resp_DHKEA_1.conf, Resp_DHKEA_1.confA] at eKey'
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_DHKEA_1, List.mem_singleton] at ha
    subst ha
    exact .inl ⟨rfl, hpos0, .inr ⟨σ.B, σ.A, σ.eb, σ.X, _, rfl, he, hlb, hXn, hA⟩⟩
  have hj : ActionAt tr'.erase tr.length (LAction.user (Action.Sid fr[0] ⟪σ.B, σ.A, add(⟪pub "1", σ.X⟫,
      ⟪pub "2", gx (hx fr[0] σ.eb)⟫), pub "Respo", pub "DHKEA"⟫)) :=
    actionAt_of_loggedAt hlog (by simp only [Resp_DHKEA_1, List.mem_singleton]; rfl)
  have htl : tr.length - 1 + 1 = tr.length := by have := fresh_pos he.2.1 hpos0; omega
  have he' := ephOk_later hle he
  have hlb' := ltkR_later hle hlb
  have hla' := pkOk_later hle hla
  have hX' := Bytes.Publishable.mono_fast _ _ _ hle hX
  have hyi := hx_Invariant he'.2.1 hlb'.2.1.1
  have hgy := gx_publishable hbd (da_hx fr[0] σ.eb) hyi
  have hxR : (⟪σ.X ^ₜ hx fr[0] σ.eb, σ.A, σ.B, σ.X, gx (hx fr[0] σ.eb), pub "DHKEA"⟫ : Bytes).Invariant tr' :=
    tp (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨exp_Inv hX'.1 hyi, (isPub_publishable hA tr').1, (isPub_publishable hB tr').1, hX'.1, hgy.1,
        (pub_publishable _ _).1⟩)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_DHKEA_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨σ.eb, σ.lkI, he', hlb', hla', rfl, eConfA, eKey, by (first | rw [eKey] | rw [eKey']); exact key_Invariant hxR, hXn, hX', hA, hB,
        ⟨tr.length - 1, hpos0, by rw [htl]; exact hj⟩⟩
    · exact ⟨rfl, he'.2.1, he'.2.2.1⟩
  · intro m hm
    simp only [Resp_DHKEA_1, List.mem_singleton] at hm
    subst hm
    (first | rw [eConf] | rw [eConf'])
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hB tr', hgy, h2_publishable (cRD_Inv hxR (exp_Inv hX'.1 hlb'.2.1.1) hA hB hX'.1 hgy.1)
      (.inr (.inl ⟨_, _, _, _, _, _, hj, _, _, rfl⟩))⟩⟩

theorem rn2_ok : RuleInvF Resp_NAXOS_2 (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨heyf, hB, hA, hYn, hXn, hcAn, -⟩ := hwf
  simp only [Resp_NAXOS_2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨⟨eb, ea, he, hlb, hla, hY, hcA, hkey, hk, -, hX, -, -, hgen⟩, hin⟩ := hprems
  have hin' := tuple_args_publishableAC sig_knownAC rfl hin (by simp)
  have hc := hin' σ.confA (by simp)
  rw [hcA, hY] at hc
  rw [hcA, hY] at hcAn
  rw [hY] at hgen
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_NAXOS_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨hk, _, rfl, .inr (.inr (.inl ⟨σ.B, σ.A, eb, ea, σ.X, ?_, hkey, he, hlb, hla, hA, hB, hXn, hX,
        h2_conf hc, hgen, hcAn⟩))⟩
      rw [hcA, hY]; rfl
    · exact .inr ⟨_, rfl⟩
  have hacc : ActionAt tr'.erase tr.length (LAction.user (Action.Accept σ.ey σ.key)) :=
    actionAt_of_loggedAt hlog (by simp [Resp_NAXOS_2]; try rfl)
  refine ⟨?_, by simp [Resp_NAXOS_2]⟩
  intro c hc
  simp only [Resp_NAXOS_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, by rw [hkey, ksRN]; exact key_node _⟩, _, hacc⟩⟩

theorem rd2_ok : RuleInvF Resp_DHKEA_2 (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  obtain ⟨heyf, hB, hA, hYn, hXn, hcAn, -⟩ := hwf
  simp only [Resp_DHKEA_2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨⟨eb, ea, he, hlb, hla, hY, hcA, hkey, hk, -, hX, -, -, hgen⟩, hin⟩ := hprems
  have hin' := tuple_args_publishableAC sig_knownAC rfl hin (by simp)
  have hc := hin' σ.confA (by simp)
  rw [hcA, hY] at hc
  rw [hcA, hY] at hcAn
  rw [hY] at hgen
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_DHKEA_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨hk, _, rfl, .inr (.inr (.inr ⟨σ.B, σ.A, eb, ea, σ.X, ?_, hkey, he, hlb, hla, hA, hB, hXn, hX,
        h2_conf hc, hgen, hcAn⟩))⟩
      rw [hcA, hY]; rfl
    · exact .inr ⟨_, rfl⟩
  have hacc : ActionAt tr'.erase tr.length (LAction.user (Action.Accept σ.ey σ.key)) :=
    actionAt_of_loggedAt hlog (by simp [Resp_DHKEA_2]; try rfl)
  refine ⟨?_, by simp [Resp_DHKEA_2]⟩
  intro c hc
  simp only [Resp_DHKEA_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, by rw [hkey, ksRD]; exact key_node _⟩, _, hacc⟩⟩

/-! ### The reveals -/

theorem sessk_ok : RuleInv Sessk_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sessk σ.s σ.k))) (by simp [Sessk_reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨x, hkx⟩, j, hj⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Sessk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Sessk_reveal], ?_⟩
  intro m hm
  simp only [Sessk_reveal, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.RevealSessk σ.s) (by simp [Sessk_reveal])
  have he := Trace.erase.mono tr tr' hle
  intro trL hleL _
  rw [hkx, gen_corrupt (.inr rfl), hash_label]
  simp only [Label.isCorrupt_join]
  right
  rw [← hkx]
  exact ⟨σ.s, i, j, actionAt_later hleL hi, actionAt_later hleL (actionAt_later he hj)⟩⟩

theorem ltk_ok : RuleInv Ltk_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Ltk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ea))) (by simp [Ltk_reveal])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨-, ⟨hl, hlab, -⟩, -⟩ := hp
  refine ⟨by simp [Ltk_reveal], ?_⟩
  intro m hm
  simp only [Ltk_reveal, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.RevealLtk σ.A) (by simp [Ltk_reveal])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem ephk_ok : RuleInv Ephk_reveal (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Ephk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ephk σ.s σ.ek))) (by simp [Ephk_reveal])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hek, hl, hlab⟩ := hp
  refine ⟨by simp [Ephk_reveal], ?_⟩
  intro m hm
  simp only [Ephk_reveal, List.mem_singleton] at hm
  subst hm
  rw [hek]
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.RevealEphk σ.s) (by simp [Ephk_reveal])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem gend_ok : RuleInv generate_ltk_dishonest (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hp := hprems (Prem.linear (LFact.In σ.pkA)) (by simp [generate_ltk_dishonest])
  simp only [Prem.fact, stateInv_In] at hp
  refine ⟨by simp [eventInv_mkInstance, generate_ltk_dishonest, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨?_, by simp [generate_ltk_dishonest]⟩
  intro c hc
  simp only [generate_ltk_dishonest, List.mem_singleton] at hc
  subst hc
  obtain ⟨i, hi⟩ := hlog
  exact .inr ⟨Bytes.Publishable.mono_fast _ _ _ hle hp, i, _, hi, by simp [mkInstance, generate_ltk_dishonest]⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, genk_ok hbd⟩
  · exact ⟨_, gend_ok.toF⟩
  · exact ⟨_, in1_ok hbd⟩
  · exact ⟨_, in2_ok hbd⟩
  · exact ⟨_, rn1_ok hbd⟩
  · exact ⟨_, rn2_ok⟩
  · exact ⟨_, id1_ok hbd⟩
  · exact ⟨_, id2_ok hbd⟩
  · exact ⟨_, rd1_ok hbd⟩
  · exact ⟨_, rd2_ok⟩
  · exact ⟨_, sessk_ok.toF⟩
  · exact ⟨_, ltk_ok.toF⟩
  · exact ⟨_, ephk_ok.toF⟩

/-! ## One acceptance per session -/

/-- The facts of a session's first step, whose first argument is its ephemeral key. -/
def sessFact (s : Bytes) : Fact → Prop
  | .Init_1 e _ _ _ _ => e = s
  | .Init_DHKEA_1 e _ _ _ _ => e = s
  | .Resp_1 e _ _ _ _ _ _ => e = s
  | .Resp_DHKEA_1 e _ _ _ _ _ _ => e = s
  | _ => False

/-- **A session's first-step fact is the first conclusion of the step that generated its ephemeral key.** -/
theorem sess_origin {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {s : Bytes} {f : Fact}
    (hu : es[u]? = some (.st (.user f))) (hf : sessFact s f) :
    ∃ (pre0 : List (Entry Fact Action)) (r0 : Rule Fact Action) (σ0 : r0.Vars) (hs0 : List Nat),
      StepAt rules es pre0 r0 σ0 hs0 ∧ 0 < r0.nFresh ∧ u = pre0.length + r0.nFresh + 1 + 0 ∧
        s = freshValue (pre0.length + 0) 32 := by
  obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf0, rfl⟩ := fact_origin hes hu
  refine ⟨pre0, r0, σ0, hs0, hstep0, ?_⟩
  subst hf0
  rcases mem_rules hstep0.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [generate_ltk, List.length_cons, List.length_nil] at hc
    match c, hc with
    | 0, _ => simp [generate_ltk, sessFact] at hf
    | 1, _ => simp [generate_ltk, sessFact] at hf
  · simp only [generate_ltk_dishonest, List.length_cons, List.length_nil] at hc
    match c, hc with
    | 0, _ => simp [generate_ltk_dishonest, sessFact] at hf
  · simp only [Init_NAXOS_1, List.length_cons, List.length_nil] at hc
    match c, hc with
    | 0, _ =>
      simp only [Init_NAXOS_1, List.getElem_cons_zero, sessFact] at hf
      exact ⟨by decide, rfl, by rw [← hf, Init_NAXOS_1.ex, freshVec_get _ _ 0 (by decide)]⟩
    | 1, _ => simp [Init_NAXOS_1, sessFact] at hf
  · simp only [Init_NAXOS_2, List.length_cons, List.length_nil] at hc
    match c, hc with
    | 0, _ => simp [Init_NAXOS_2, sessFact] at hf
  · simp only [Resp_NAXOS_1, List.length_cons, List.length_nil] at hc
    match c, hc with
    | 0, _ =>
      simp only [Resp_NAXOS_1, List.getElem_cons_zero, sessFact] at hf
      exact ⟨by decide, rfl, by rw [← hf, Resp_NAXOS_1.ey, freshVec_get _ _ 0 (by decide)]⟩
    | 1, _ => simp [Resp_NAXOS_1, sessFact] at hf
  · simp only [Resp_NAXOS_2, List.length_cons, List.length_nil] at hc
    match c, hc with
    | 0, _ => simp [Resp_NAXOS_2, sessFact] at hf
  · simp only [Init_DHKEA_1, List.length_cons, List.length_nil] at hc
    match c, hc with
    | 0, _ =>
      simp only [Init_DHKEA_1, List.getElem_cons_zero, sessFact] at hf
      exact ⟨by decide, rfl, by rw [← hf, Init_DHKEA_1.ex, freshVec_get _ _ 0 (by decide)]⟩
    | 1, _ => simp [Init_DHKEA_1, sessFact] at hf
  · simp only [Init_DHKEA_2, List.length_cons, List.length_nil] at hc
    match c, hc with
    | 0, _ => simp [Init_DHKEA_2, sessFact] at hf
  · simp only [Resp_DHKEA_1, List.length_cons, List.length_nil] at hc
    match c, hc with
    | 0, _ =>
      simp only [Resp_DHKEA_1, List.getElem_cons_zero, sessFact] at hf
      exact ⟨by decide, rfl, by rw [← hf, Resp_DHKEA_1.ey, freshVec_get _ _ 0 (by decide)]⟩
    | 1, _ => simp [Resp_DHKEA_1, sessFact] at hf
  · simp only [Resp_DHKEA_2, List.length_cons, List.length_nil] at hc
    match c, hc with
    | 0, _ => simp [Resp_DHKEA_2, sessFact] at hf
  · simp [Sessk_reveal] at hc
  · simp [Ltk_reveal] at hc
  · simp [Ephk_reveal] at hc

/-- **A session accepts once**: an acceptance consumes the linear fact of the session's first step,
    stored once. -/
theorem accept_unique (hd : TraceDisjoint Fact Action) {tr : ExecTrace} (hr : tr.Reachable transition)
    (hlin : Linear Action tr) {i i' : Nat} {s k k' : Bytes}
    (h : ActionAt tr i (LAction.user (Action.Accept s k))) (h' : ActionAt tr i' (LAction.user (Action.Accept s k'))) :
    i = i' := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  have key : ∀ x k0, ActionAt (build es) x (.user (Action.Accept s k0)) →
      ∃ ri u, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧ ∃ f, es[u]? = some (.st (.user f)) ∧ sessFact s f := by
    intro x k0 hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [generate_ltk] at hact
    · simp [generate_ltk_dishonest] at hact
    · simp [Init_NAXOS_1] at hact
    · simp only [Init_NAXOS_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        Action.Accept.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl3 : hs.length = 3 := by have := hstep.checks.1; simpa [Init_NAXOS_2] using this
      match hs, hl3 with
      | [h1, h2, h3], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.Init_1 σ.ex σ.A σ.B σ.ea σ.X)), h1)
          (by simp [Init_NAXOS_2])
        exact ⟨_, h1, hri, by simp [Rule.instAt, mkInstance, Init_NAXOS_2, Prem.isLinear], _, hst, rfl⟩
    · simp [Resp_NAXOS_1] at hact
    · simp only [Resp_NAXOS_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        Action.Accept.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl3 : hs.length = 2 := by have := hstep.checks.1; simpa [Resp_NAXOS_2] using this
      match hs, hl3 with
      | [h1, h2], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.Resp_1 σ.ey σ.B σ.A σ.Y σ.X σ.confA σ.key)), h1)
          (by simp [Resp_NAXOS_2])
        exact ⟨_, h1, hri, by simp [Rule.instAt, mkInstance, Resp_NAXOS_2, Prem.isLinear], _, hst, rfl⟩
    · simp [Init_DHKEA_1] at hact
    · simp only [Init_DHKEA_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        Action.Accept.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl3 : hs.length = 3 := by have := hstep.checks.1; simpa [Init_DHKEA_2] using this
      match hs, hl3 with
      | [h1, h2, h3], _ =>
        obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.Init_DHKEA_1 σ.ex σ.A σ.B σ.ea σ.X)), h1)
          (by simp [Init_DHKEA_2])
        exact ⟨_, h1, hri, by simp [Rule.instAt, mkInstance, Init_DHKEA_2, Prem.isLinear], _, hst, rfl⟩
    · simp [Resp_DHKEA_1] at hact
    · simp only [Resp_DHKEA_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        Action.Accept.injEq] at hact
      obtain ⟨rfl, -⟩ := hact
      have hl3 : hs.length = 2 := by have := hstep.checks.1; simpa [Resp_DHKEA_2] using this
      match hs, hl3 with
      | [h1, h2], _ =>
        obtain ⟨-, hst⟩ := hstep.prem
          (Prem.linear (.user (Fact.Resp_DHKEA_1 σ.ey σ.B σ.A σ.Y σ.X σ.confA σ.key)), h1) (by simp [Resp_DHKEA_2])
        exact ⟨_, h1, hri, by simp [Rule.instAt, mkInstance, Resp_DHKEA_2, Prem.isLinear], _, hst, rfl⟩
    · simp [Sessk_reveal] at hact
    · simp [Ltk_reveal] at hact
    · simp [Ephk_reveal] at hact
  obtain ⟨ri, u, hri, hu0, f, hf, hsf⟩ := key i k h
  obtain ⟨ri', u', hri', hu0', f', hf', hsf'⟩ := key i' k' h'
  obtain ⟨pre0, r0, σ0, hs0, hst0, hn0, rfl, hs1⟩ := sess_origin hes hf hsf
  obtain ⟨pre0', r0', σ0', hs0', hst0', hn0', rfl, hs1'⟩ := sess_origin hes hf' hsf'
  obtain ⟨hp, rfl, -⟩ := hst0.fresh_unique rule_names_nodup hst0' hn0 hn0' (hs1.symm.trans hs1')
  rw [hp] at hu0
  exact (hl i i' 0 0 _ ri ri' hri hri' hu0 hu0').1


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

/-- The elements of a completed session's messages. -/
def el3 (X Y A c : Bytes) : List Bytes := [⟪pub "1", X⟫, ⟪pub "2", Y⟫, ⟪pub "3", ⟪A, c⟫⟫]

theorem com3_eq (X Y A c : Bytes) : com3 X Y A c = node "add" ((el3 X Y A c).mergeSort ule) := by
  unfold com3
  rw [eu, eu, mkUnionN3 (pair_flat _ _) (pair_flat _ _) (pair_flat _ _)]
  exact mkUnionN_flat (by simp [pair_flat]) (by simp)

theorem com2_eq (X Y : Bytes) : com2 X Y = node "add" ([⟪pub "1", X⟫, ⟪pub "2", Y⟫].mergeSort ule) := by
  unfold com2; rw [eu]; exact mkUnionN_flat (by simp [pair_flat]) (by simp)

theorem com3_nu {X Y A c : Bytes} : ∀ e ∈ (unionArgsN "add") (com3 X Y A c), ∀ xs, e ≠ node "add" xs := by
  intro e he xs
  rw [com3_eq, unionArgsN_self] at he
  have he' := (List.mergeSort_perm _ ule).subset he
  simp only [el3, List.mem_cons, List.not_mem_nil, or_false] at he'
  rcases he' with rfl | rfl | rfl <;> exact pair_ne_union _ _ _

theorem com2_nu {X Y : Bytes} : ∀ e ∈ (unionArgsN "add") (com2 X Y), ∀ xs, e ≠ node "add" xs := by
  intro e he xs
  rw [com2_eq, unionArgsN_self] at he
  have he' := (List.mergeSort_perm _ ule).subset he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
  rcases he' with rfl | rfl <;> exact pair_ne_union _ _ _

theorem pair_nu {a b : Bytes} : ∀ e ∈ (unionArgsN "add") ⟪a, b⟫, ∀ xs, e ≠ node "add" xs := by
  rw [pair_flat]; intro e he xs; simp only [List.mem_singleton] at he; subst he; exact pair_ne_union _ _ _

theorem mem_com3_1 {X Y A c : Bytes} : ⟪pub "1", X⟫ ∈ (unionArgsN "add") (com3 X Y A c) := by
  rw [com3_eq, unionArgsN_self]; exact (List.mergeSort_perm _ ule).symm.subset (by simp [el3])

theorem mem_com3_2 {X Y A c : Bytes} : ⟪pub "2", Y⟫ ∈ (unionArgsN "add") (com3 X Y A c) := by
  rw [com3_eq, unionArgsN_self]; exact (List.mergeSort_perm _ ule).symm.subset (by simp [el3])

theorem mem_com2_2 {X Y : Bytes} : ⟪pub "2", Y⟫ ∈ (unionArgsN "add") (com2 X Y) := by
  rw [com2_eq, unionArgsN_self]; exact (List.mergeSort_perm _ ule).symm.subset (by simp)

/-- `mc` contained in (or equal to) a completed session's messages: its elements are among them. -/
theorem sub_el3 {mc X Y A c : Bytes} (hm : ∀ e ∈ (unionArgsN "add") mc, ∀ xs, e ≠ node "add" xs)
    (h : (∃ rest, IsNormal sig rest ∧ add(mc, rest) = com3 X Y A c) ∨ mc = com3 X Y A c) :
    ∀ e ∈ (unionArgsN "add") mc, e ∈ el3 X Y A c := by
  intro e he
  have hp := List.mergeSort_perm (el3 X Y A c) ule
  rcases h with ⟨rest, -, h⟩ | rfl
  · rw [eu, com3_eq] at h
    exact hp.subset (mem_of_mkUnionN_eq hm h e he)
  · rw [com3_eq, unionArgsN_self] at he
    exact hp.subset he

theorem mem_el3 {t : String} {v X Y A c : Bytes} (h : ⟪pub t, v⟫ ∈ el3 X Y A c) :
    (t = "1" ∧ v = X) ∨ (t = "2" ∧ v = Y) ∨ (t = "3" ∧ v = ⟪A, c⟫) := by
  simp only [el3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> obtain ⟨ht, rfl⟩ := tuple2_inj h <;> have ht' := pub_eq_pub.1 ht
  · exact .inl ⟨ht', rfl⟩
  · exact .inr (.inl ⟨ht', rfl⟩)
  · exact .inr (.inr ⟨ht', rfl⟩)

/-- The first half-key of a matching identifier's messages is the test's. -/
theorem sub_X {mc X Y A c X' : Bytes} (hm : ∀ e ∈ (unionArgsN "add") mc, ∀ xs, e ≠ node "add" xs)
    (h : (∃ rest, IsNormal sig rest ∧ add(mc, rest) = com3 X Y A c) ∨ mc = com3 X Y A c)
    (hx : ⟪pub "1", X'⟫ ∈ (unionArgsN "add") mc) : X' = X := by
  rcases mem_el3 (sub_el3 hm h _ hx) with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · simp at h
  · simp at h

/-- The second half-key of a matching identifier's messages is the test's. -/
theorem sub_Y {mc X Y A c Y' : Bytes} (hm : ∀ e ∈ (unionArgsN "add") mc, ∀ xs, e ≠ node "add" xs)
    (h : (∃ rest, IsNormal sig rest ∧ add(mc, rest) = com3 X Y A c) ∨ mc = com3 X Y A c)
    (hy : ⟪pub "2", Y'⟫ ∈ (unionArgsN "add") mc) : Y' = Y := by
  rcases mem_el3 (sub_el3 hm h _ hy) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · simp at h
  · exact h
  · simp at h

theorem com3_inj {X Y A c X' Y' A' c' : Bytes} (h : com3 X Y A c = com3 X' Y' A' c') :
    X = X' ∧ Y = Y' ∧ A = A' ∧ c = c' := by
  have h1 := sub_X com3_nu (.inr h) mem_com3_1
  have h2 := sub_Y com3_nu (.inr h) mem_com3_2
  have h3 := sub_el3 com3_nu (.inr h) _
    (show ⟪pub "3", ⟪A, c⟫⟫ ∈ (unionArgsN "add") (com3 X Y A c) by
      rw [com3_eq, unionArgsN_self]; exact (List.mergeSort_perm _ ule).symm.subset (by simp [el3]))
  rcases mem_el3 h3 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · simp at h
  · simp at h
  · exact ⟨h1, h2, (tuple2_inj h).1, (tuple2_inj h).2⟩

/-! ## The lemma -/

/-- The conclusion of `eCK_key_secrecy` for the test session `test`. -/
def Concl (tr : ExecTrace) (test A B com role proto : Bytes) (i1 : Nat) : Prop :=
  (∃ i3_t, ActionAt tr i3_t (LAction.user (Action.RevealSessk test))) ∨
  (∃ i5 i6, ActionAt tr i5 (LAction.user (Action.RevealLtk A)) ∧
    ActionAt tr i6 (LAction.user (Action.RevealEphk test))) ∨
  (∃ ms i3_t mRole mCom, IsNormal sig mCom ∧
      (ActionAt tr i3_t (LAction.user (Action.Sid ms ⟪B, A, mCom, mRole, proto⟫)) ∧ ¬mRole = role ∧
        ((∃ rest, IsNormal sig rest ∧ add(mCom, rest) = com) ∨ mCom = com) ∧
        ¬∃ i4_t sid, ActionAt tr i4_t (LAction.user (Action.Sid ms sid)) ∧ i3_t < i4_t) ∧
      ((∃ i5, ActionAt tr i5 (LAction.user (Action.RevealSessk ms))) ∨
        ∃ i5 i6, ActionAt tr i5 (LAction.user (Action.RevealLtk B)) ∧
          ActionAt tr i6 (LAction.user (Action.RevealEphk ms)))) ∨
  ((¬∃ ms i3_t mRole mCom, IsNormal sig mCom ∧
      ActionAt tr i3_t (LAction.user (Action.Sid ms ⟪B, A, mCom, mRole, proto⟫)) ∧ ¬mRole = role ∧
      ((∃ rest, IsNormal sig rest ∧ add(mCom, rest) = com) ∨ mCom = com) ∧
      ¬∃ i4_t sid, ActionAt tr i4_t (LAction.user (Action.Sid ms sid)) ∧ i3_t < i4_t) ∧
    ∃ i5, ActionAt tr i5 (LAction.user (Action.RevealLtk B)) ∧ i5 < i1)

/-- A session matching the test session (case 3 of the lemma, without the reveals). -/
def Matching (tr : ExecTrace) (A B com role proto ms : Bytes) : Prop :=
  ∃ i3_t mRole mCom, IsNormal sig mCom ∧
    ActionAt tr i3_t (LAction.user (Action.Sid ms ⟪B, A, mCom, mRole, proto⟫)) ∧ ¬mRole = role ∧
    ((∃ rest, IsNormal sig rest ∧ add(mCom, rest) = com) ∨ mCom = com) ∧
    ¬∃ i4_t sid, ActionAt tr i4_t (LAction.user (Action.Sid ms sid)) ∧ i3_t < i4_t

theorem concl_match {tr : ExecTrace} {test A B com role proto ms : Bytes} {i1 : Nat}
    (hm : Matching tr A B com role proto ms)
    (hr : (∃ i5, ActionAt tr i5 (LAction.user (Action.RevealSessk ms))) ∨
      ∃ i5 i6, ActionAt tr i5 (LAction.user (Action.RevealLtk B)) ∧ ActionAt tr i6 (LAction.user (Action.RevealEphk ms))) :
    Concl tr test A B com role proto i1 := by
  obtain ⟨i3, mRole, mCom, hn, hS, hne, hsub, hlast⟩ := hm
  exact .inr (.inr (.inl ⟨ms, i3, mRole, mCom, hn, ⟨hS, hne, hsub, hlast⟩, hr⟩))

/-- No matching session, and the peer's key revealed before the test session accepted (case 4). -/
theorem concl_nomatch {tr : ExecTrace} {test A B com role proto : Bytes} {i1 c : Nat}
    (hno : ∀ ms, ¬ Matching tr A B com role proto ms)
    (hc : ActionAt tr c (LAction.user (Action.RevealLtk B))) (hlt : c < i1) :
    Concl tr test A B com role proto i1 :=
  .inr (.inr (.inr ⟨fun ⟨ms, i3, mRole, mCom, hn, hS, hne, hsub, hlast⟩ =>
    hno ms ⟨i3, mRole, mCom, hn, hS, hne, hsub, hlast⟩, c, hc, hlt⟩))

/-- A long-term key of an agent: corrupt only if the agent's key was revealed. -/
theorem ltk_corrupted {trP : ProofTrace} {j : Nat} {l A : Bytes} (h : ltkR l A (trP.prefix j))
    (hc : (l.label trP).IsCorrupt trP.erase) : ∃ c, ActionAt trP.erase c (LAction.user (Action.RevealLtk A)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.2.1.1), h.2.1.2.1] at hc
  exact hc

/-- A long-term key corrupt on a prefix: the agent's key was revealed before. -/
theorem ltk_corrupted_at {trP : ProofTrace} {j : Nat} {l A : Bytes} (h : ltkR l A (trP.prefix j))
    (hc : (l.label (trP.prefix j)).IsCorrupt (trP.prefix j).erase) :
    ∃ c, c < j ∧ ActionAt trP.erase c (LAction.user (Action.RevealLtk A)) := by
  rw [h.2.1.2.1] at hc
  obtain ⟨c, hc⟩ := hc
  rw [Trace.erase_prefix] at hc
  obtain ⟨hlt, hc⟩ := actionAt_prefix hc
  exact ⟨c, hlt, hc⟩

theorem eph_corrupted {trP : ProofTrace} {j : Nat} {e : Bytes} (h : ephOk e (trP.prefix j))
    (hc : (e.label trP).IsCorrupt trP.erase) : ∃ c, ActionAt trP.erase c (LAction.user (Action.RevealEphk e)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.2.1), h.2.2.1] at hc
  exact hc

theorem eph_corrupted_at {trP : ProofTrace} {j : Nat} {e : Bytes} (h : ephOk e (trP.prefix j))
    (hc : (e.label (trP.prefix j)).IsCorrupt (trP.prefix j).erase) :
    ∃ c, ActionAt trP.erase c (LAction.user (Action.RevealEphk e)) := by
  rw [h.2.2.1] at hc
  obtain ⟨c, hc⟩ := hc
  rw [Trace.erase_prefix] at hc
  exact ⟨c, (actionAt_prefix hc).2⟩

/-- `RegKeyUnique`: an agent's registered long-term keys are one. -/
theorem ltk_unique {trP : ProofTrace} (hres : Restrictions trP.erase) {j j' : Nat} {A l l' : Bytes}
    (h1 : ltkR l A (trP.prefix j)) (h2 : ltkR l' A (trP.prefix j')) : l = l' := by
  obtain ⟨r, hr, rfl⟩ := keyReg_later (prefix_erase_le trP j) h1.2.2
  obtain ⟨r', hr', rfl⟩ := keyReg_later (prefix_erase_le trP j') h2.2.2
  rw [hres.1 r r' A ⟨hr, hr'⟩]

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

/-- **No identifier of a session after its acceptance**: a later first step would generate the session's
    ephemeral key after it was used, a later second step would be a second acceptance. -/
theorem no_later_acc (hd : TraceDisjoint Fact Action) {trP : ProofTrace} (hr : trP.erase.Reachable transition)
    (hlin : Linear Action trP.erase) (hinv : trP.Invariant) {s k : Bytes} {j : Nat}
    (hj : ActionAt trP.erase j (LAction.user (Action.Accept s k))) (he : s.Invariant (trP.prefix j)) :
    ¬∃ i4 sid, ActionAt trP.erase i4 (LAction.user (Action.Sid s sid)) ∧ j < i4 := by
  rintro ⟨i4, sid, h4, hlt⟩
  obtain ⟨ri, hri, hmem, hS⟩ := act_inv hinv h4
  rcases hS with ⟨-, hfr, -⟩ | ⟨k4, hacts⟩
  · have h1 := fresh_pos he hfr
    have h2 := actionAt_le_length h4
    have h3 := actionAt_le_length hj
    rw [Trace.length_prefix, Trace.length_prefix] at h1
    omega
  · have hacc : ActionAt trP.erase i4 (LAction.user (Action.Accept s k4)) := ⟨ri, hri, by rw [hacts]; simp⟩
    have := accept_unique hd hr hlin hj hacc
    omega

/-- **No identifier of a responder after its first one**, if it never accepts. -/
theorem no_later_r1 {trP : ProofTrace} (hinv : trP.Invariant) {s : Bytes} {q : Nat}
    (hfq : s = freshAt (q - 1)) (hq1 : 1 ≤ q)
    (hno : ¬∃ c k, ActionAt trP.erase c (LAction.user (Action.Accept s k))) :
    ¬∃ i4 sid, ActionAt trP.erase i4 (LAction.user (Action.Sid s sid)) ∧ q < i4 := by
  rintro ⟨i4, sid, h4, hlt⟩
  obtain ⟨ri, hri, hmem, hS⟩ := act_inv hinv h4
  rcases hS with ⟨-, hfr, -⟩ | ⟨k4, hacts⟩
  · have h2 := actionAt_le_length h4
    rw [Trace.length_prefix] at hfr
    rw [hfq] at hfr
    have := freshAt_inj hfr
    omega
  · exact hno ⟨i4, k4, ri, hri, by rw [hacts]; simp⟩

/-- The identifier logged with an acceptance. -/
theorem acc_sid {trP : ProofTrace} (hinv : trP.Invariant) {s k : Bytes} {j : Nat}
    (hj : ActionAt trP.erase j (LAction.user (Action.Accept s k))) :
    k.Invariant (trP.prefix j) ∧ ∃ sid, ActionAt trP.erase j (LAction.user (Action.Sid s sid)) ∧
      (sessIN s sid k (trP.prefix j) ∨ sessID s sid k (trP.prefix j) ∨ sessRN s sid k (trP.prefix j) ∨
        sessRD s sid k (trP.prefix j)) := by
  obtain ⟨ri, hri, -, hk, sid, hacts, hS⟩ := act_inv hinv hj
  exact ⟨hk, sid, ⟨ri, hri, by rw [hacts]; simp⟩, hS⟩

/-- Two identifiers logged at one index are one (a step logs one). -/
theorem sid_same {trP : ProofTrace} (hinv : trP.Invariant) {s s' sid sid' : Bytes} {j : Nat}
    (h : ActionAt trP.erase j (LAction.user (Action.Sid s sid)))
    (h' : ActionAt trP.erase j (LAction.user (Action.Sid s' sid'))) : s = s' ∧ sid = sid' := by
  obtain ⟨ri, hri, hm, hS⟩ := act_inv hinv h
  obtain ⟨ri', hri', hm'⟩ := h'
  obtain rfl := eventLoggedAt_unique hri' hri
  rcases hS with ⟨hacts, -⟩ | ⟨k, hacts⟩ <;> rw [hacts] at hm' <;> simp at hm' <;> exact ⟨hm'.1.symm, hm'.2.symm⟩

/-! ### Tuples and keys -/

theorem tuple7_inj {a b c d e f g a' b' c' d' e' f' g' : Bytes}
    (h : ⟪a, b, c, d, e, f, g⟫ = ⟪a', b', c', d', e', f', g'⟫) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' := by
  have := tuple_inj_of_free pair_free (by simp) h
  simpa using this

theorem tuple8_inj {a b c d e f g i a' b' c' d' e' f' g' i' : Bytes}
    (h : ⟪a, b, c, d, e, f, g, i⟫ = ⟪a', b', c', d', e', f', g', i'⟫) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ i = i' := by
  have := tuple_inj_of_free pair_free (by simp) h
  simpa using this

theorem pair_ne_pub {a b : Bytes} {p : String} : ⟪a, b⟫ ≠ pub p := by
  rw [pair_node]; intro h
  have := congrArg (fun x => x.view? AppF) h
  simp only [view_node] at this
  cases this

/-- An 8-tuple is no 6-tuple ending in a name. -/
theorem t8_ne_t6 {a b c d e f g i a' b' c' d' e' : Bytes} {p : String} :
    ⟪a, b, c, d, e, f, g, i⟫ ≠ ⟪a', b', c', d', e', pub p⟫ := by
  intro h
  have h' : ⟪a, ⟪b, ⟪c, ⟪d, ⟪e, ⟪f, ⟪g, i⟫⟫⟫⟫⟫⟫⟫ = ⟪a', ⟪b', ⟪c', ⟪d', ⟪e', pub p⟫⟫⟫⟫⟫ := h
  have h5 := (tuple2_inj (tuple2_inj (tuple2_inj (tuple2_inj (tuple2_inj h').2).2).2).2).2
  exact pair_ne_pub h5

/-- A 7-tuple ending in a name is no 8-tuple. -/
theorem t7_ne_t8 {a b c d e f a' b' c' d' e' f' g' i' : Bytes} {p : String} :
    ⟪a, b, c, d, e, f, pub p⟫ ≠ ⟪a', b', c', d', e', f', g', i'⟫ := by
  intro h
  have h' : ⟪a, ⟪b, ⟪c, ⟪d, ⟪e, ⟪f, pub p⟫⟫⟫⟫⟫⟫ = ⟪a', ⟪b', ⟪c', ⟪d', ⟪e', ⟪f', ⟪g', i'⟫⟫⟫⟫⟫⟫⟫ := h
  have h6 := (tuple2_inj (tuple2_inj (tuple2_inj (tuple2_inj (tuple2_inj (tuple2_inj h').2).2).2).2).2).2
  exact pair_ne_pub h6.symm

theorem com2_inj {X Y X' Y' : Bytes} (h : com2 X Y = com2 X' Y') : X = X' ∧ Y = Y' := by
  unfold com2 at h
  rw [eu, eu] at h
  have hp := mkUnionN_flat_inj (by simp [pair_flat]) (by simp [pair_flat]) (by simp) (by simp) h
  have h1 := hp.subset (show ⟪pub "1", X⟫ ∈ [⟪pub "1", X⟫, ⟪pub "2", Y⟫] by simp)
  have h2 := hp.subset (show ⟪pub "2", Y⟫ ∈ [⟪pub "1", X⟫, ⟪pub "2", Y⟫] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd (tuple2_inj h2).1 (pub_ne (by decide))
    · exact ⟨(tuple2_inj h1).2, (tuple2_inj h2).2⟩
  · exact absurd (tuple2_inj h1).1 (pub_ne (by decide))

theorem com2_ne_com3 {X Y X' Y' A c : Bytes} : com2 X Y ≠ com3 X' Y' A c := by
  rw [com2_eq, com3_eq]; intro h
  have := congrArg List.length (node_inj h).2
  rw [List.length_mergeSort, List.length_mergeSort] at this
  simp [el3] at this

theorem pair_ne_com3 {a b X Y A c : Bytes} : ⟪a, b⟫ ≠ com3 X Y A c := by
  rw [com3_eq]; exact pair_ne_union _ _ _

/-- The key `node "second" [node "h" [x]]` gives `x`. -/
theorem key_x {x y : Bytes} (h : node "second" [node "h" [x]] = second(h(y))) : x = y := by
  rw [key_node] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := (node_inj h1).2
  simpa using h2

theorem h2_inj {x y : Bytes} (h : h2(x) = h2(y)) : x = y := by
  rw [eh2, eh2] at h; simpa using (node_inj h).2

/-- An exponent `h1(<e, l>)` corrupt on the trace: the ephemeral key and the long-term key were revealed. -/
theorem hx_revealed {trP : ProofTrace} {p q : Nat} {e l A : Bytes} (he : ephOk e (trP.prefix p))
    (hl : ltkR l A (trP.prefix q)) (h : ((hx e l).label trP).IsCorrupt trP.erase) :
    (∃ i, ActionAt trP.erase i (LAction.user (Action.RevealLtk A))) ∧
      ∃ i, ActionAt trP.erase i (LAction.user (Action.RevealEphk e)) := by
  obtain ⟨h1, h2⟩ := hx_corrupt h
  exact ⟨ltk_corrupted hl h2, eph_corrupted he h1⟩

/-- As `hx_revealed`, on a prefix. -/
theorem hx_revealed_at {trP : ProofTrace} {p : Nat} {e l A : Bytes} (he : ephOk e (trP.prefix p))
    (hl : ltkR l A (trP.prefix p)) (h : ((hx e l).label (trP.prefix p)).IsCorrupt (trP.prefix p).erase) :
    (∃ i, ActionAt trP.erase i (LAction.user (Action.RevealLtk A))) ∧
      ∃ i, ActionAt trP.erase i (LAction.user (Action.RevealEphk e)) := by
  obtain ⟨h1, h2⟩ := hx_corrupt h
  obtain ⟨c, -, hc⟩ := ltk_corrupted_at hl h2
  exact ⟨⟨c, hc⟩, eph_corrupted_at he h1⟩

/-- **An honest agent's registered key is honest**: `RegKeyUnique` makes its registrations one, and that event
    logged `Honest(A)`. -/
theorem pk_honest {trP : ProofTrace} (hinv : trP.Invariant) (hres : Restrictions trP.erase) {A p : Bytes} {i j : Nat}
    (hH : ActionAt trP.erase i (LAction.user (Action.Honest A))) (hp : pkOk A p (trP.prefix j)) :
    ∃ l, p = gx l ∧ ltkR l A (trP.prefix j) := by
  rcases hp with h | ⟨-, j', ri, hri, hacts⟩
  · exact h
  · exfalso
    obtain ⟨ri0, hri0, -, hacts0⟩ := act_inv hinv hH
    have hreg : ActionAt trP.erase i (LAction.user (Action.RegKey A)) := ⟨ri0, hri0, by rw [hacts0]; simp⟩
    rw [Trace.erase_prefix] at hri
    have hri' := Trace.EventLoggedAt.mono ri j' _ _ (Trace.prefix_le _ j) hri
    have hreg' : ActionAt trP.erase j' (LAction.user (Action.RegKey A)) := ⟨ri, hri', by rw [hacts]; simp⟩
    obtain rfl := hres.1 i j' A ⟨hreg, hreg'⟩
    obtain rfl := eventLoggedAt_unique hri' hri0
    have h2 := hacts.symm.trans hacts0
    simp only [List.cons.injEq, List.nil_eq, reduceCtorEq, and_false] at h2

/-! ### Matching sessions -/

/-- A session that accepted with the matching identifier is a matching session. -/
theorem match_acc (hd : TraceDisjoint Fact Action) {trP : ProofTrace} (hr : trP.erase.Reachable transition)
    (hlin : Linear Action trP.erase) (hinv : trP.Invariant) {s k A B com role mRole proto : Bytes} {j : Nat}
    (hj : ActionAt trP.erase j (LAction.user (Action.Accept s k)))
    (hS : ActionAt trP.erase j (LAction.user (Action.Sid s ⟪B, A, com, mRole, proto⟫)))
    (hne : ¬mRole = role) (hn : IsNormal sig com) (he : s.Invariant (trP.prefix j)) :
    Matching trP.erase A B com role proto s :=
  ⟨j, mRole, com, hn, hS, hne, .inr rfl, no_later_acc hd hr hlin hinv hj he⟩

/-- **A responder's first step with the test's half-keys gives a matching session**: the first identifier,
    if the responder never accepted, or the identifier of its acceptance (`hcomp`). -/
theorem match_r1 (hd : TraceDisjoint Fact Action) {trP : ProofTrace} (hr : trP.erase.Reachable transition)
    (hlin : Linear Action trP.erase) (hinv : trP.Invariant) {s0 A B X Y cI proto : Bytes} {q : Nat}
    (hq : ActionAt trP.erase q (LAction.user (Action.Sid s0 ⟪B, A, com2 X Y, pub "Respo", proto⟫)))
    (hX : IsNormal sig X) (hY : IsNormal sig Y) (hA : isPub A = true) (hc : IsNormal sig cI)
    (hcomp : ∀ c k0 sid, ActionAt trP.erase c (LAction.user (Action.Accept s0 k0)) →
      ActionAt trP.erase c (LAction.user (Action.Sid s0 sid)) →
      sid = ⟪B, A, com3 X Y A cI, pub "Respo", proto⟫ ∧ s0.Invariant (trP.prefix c)) :
    Matching trP.erase A B (com3 X Y A cI) (pub "Init") proto s0 := by
  have hne : ¬ (pub "Respo" = pub "Init") := pub_ne (by decide)
  by_cases hacc : ∃ c k0, ActionAt trP.erase c (LAction.user (Action.Accept s0 k0))
  · obtain ⟨c, k0, hc0⟩ := hacc
    obtain ⟨-, sid, hS, -⟩ := acc_sid hinv hc0
    obtain ⟨rfl, he⟩ := hcomp c k0 sid hc0 hS
    exact match_acc hd hr hlin hinv hc0 hS hne (nCom3 hX hY hA hc) he
  · obtain ⟨ri, hri, hm, hS⟩ := act_inv hinv hq
    rcases hS with ⟨-, hfr, hsh⟩ | ⟨k4, hacts⟩
    · have he : s0.Invariant (trP.prefix q) := by
        rcases hsh with ⟨_, _, _, _, -, he, -⟩ | ⟨_, _, _, _, _, -, he, -⟩ <;> exact he.2.1
      have h1 := fresh_pos he hfr
      have h2 := actionAt_le_length hq
      rw [Trace.length_prefix] at hfr h1
      have hq1 : 1 ≤ q := by omega
      refine ⟨q, pub "Respo", com2 X Y, nCom2 hX hY, hq, hne, .inl ⟨⟪pub "3", ⟪A, cI⟫⟫, nRest hA hc, rfl⟩,
        no_later_r1 hinv (by rw [hfr]; congr 1; omega) hq1 hacc⟩
    · exact (hacc ⟨q, k4, ri, hri, by rw [hacts]; simp⟩).elim

/-- The position of a first step: its ephemeral key is the fresh value before it. -/
theorem first_pos {trP : ProofTrace} (hinv : trP.Invariant) {s0 B A X Y proto : Bytes} {q : Nat}
    (hq : ActionAt trP.erase q (LAction.user (Action.Sid s0 ⟪B, A, com2 X Y, pub "Respo", proto⟫))) :
    s0 = freshAt (q - 1) ∧ 1 ≤ q := by
  obtain ⟨ri, hri, hm, hS⟩ := act_inv hinv hq
  rcases hS with ⟨-, hfr, hsh⟩ | ⟨k4, hacts⟩
  · have he : s0.Invariant (trP.prefix q) := by
      rcases hsh with ⟨_, _, _, _, -, he, -⟩ | ⟨_, _, _, _, _, -, he, -⟩ <;> exact he.2.1
    have h1 := fresh_pos he hfr
    have h2 := actionAt_le_length hq
    rw [Trace.length_prefix] at hfr h1
    exact ⟨by rw [hfr]; congr 1; omega, by omega⟩
  · exfalso
    have hacc : ActionAt trP.erase q (LAction.user (Action.Accept s0 k4)) := ⟨ri, hri, by rw [hacts]; simp⟩
    obtain ⟨-, sid, hS', hsh⟩ := acc_sid hinv hacc
    obtain ⟨-, rfl⟩ := sid_same hinv hq hS'
    rcases hsh with ⟨_, _, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩ <;>
      exact com2_ne_com3 (tuple5_inj h2).2.2.1

/-- Two first steps of one ephemeral key are one. -/
theorem same_first {trP : ProofTrace} (hinv : trP.Invariant) {s0 sidA sidB : Bytes} {t1 q : Nat}
    (h1 : s0 = freshAt t1) (hg : ActionAt trP.erase (t1 + 1) (LAction.user (Action.Sid s0 sidA)))
    (hq : ActionAt trP.erase q (LAction.user (Action.Sid s0 sidB))) (hfq : s0 = freshAt (q - 1)) (hq1 : 1 ≤ q) :
    sidA = sidB := by
  have := freshAt_inj (h1.symm.trans hfq)
  rw [show t1 + 1 = q by omega] at hg
  exact (sid_same hinv hg hq).2

theorem com3_def (X Y A c : Bytes) :
    add(add(⟪pub "1", X⟫, ⟪pub "2", Y⟫), ⟪pub "3", ⟪A, c⟫⟫) = com3 X Y A c := rfl

/-- The `kstring` of a NAXOS-C responder with the initiator's half-key and keys is the initiator's. -/
theorem ksRN_eq (hbd : BytesDisjoint) {ey eb ea A B t : Bytes} (heb : isFresh eb = true) (hea : isFresh ea = true) :
    ksRN (gx (hx t ea)) ey eb (gx ea) A B = ksIN (gx (hx ey eb)) t ea (gx eb) A B := by
  unfold ksRN ksIN
  rw [dh_comm hbd (da_fresh hbd hea) (da_hx ey eb), dh_comm hbd (da_hx t ea) (da_fresh hbd heb),
    dh_comm hbd (da_hx t ea) (da_hx ey eb)]

/-- The `kstring` of a DHKEA responder with the initiator's half-key is the initiator's. -/
theorem ksRD_eq (hbd : BytesDisjoint) {ey eb ea A B t : Bytes} :
    ksRD (gx (hx t ea)) ey eb A B = ksID (gx (hx ey eb)) t ea A B := by
  unfold ksRD ksID
  rw [dh_comm hbd (da_hx t ea) (da_hx ey eb)]

/-! ### A NAXOS-C initiator's test session -/

theorem concl_IN (hbd : BytesDisjoint) (hd : TraceDisjoint Fact Action) {trP : ProofTrace}
    (hr : trP.erase.Reachable transition) (hlin : Linear Action trP.erase) (hinv : trP.Invariant)
    (hres : Restrictions trP.erase) {t A B ea eb Y : Bytes} {i1 i2 iA : Nat}
    (hHA : ActionAt trP.erase iA (LAction.user (Action.Honest A)))
    (he : ephOk t (trP.prefix i1)) (hla : ltkR ea A (trP.prefix i1)) (hlb : ltkR eb B (trP.prefix i1))
    (hA : isPub A = true) (hYn : IsNormal sig Y)
    (hmac : confOk (cRN (ksIN Y t ea (gx eb) A B) A B (gx (hx t ea)) Y) (trP.prefix i1))
    (hnc : IsNormal sig h2(cIN (ksIN Y t ea (gx eb) A B) A B (gx (hx t ea)) Y))
    (hK : ActionAt trP.erase i2 (LAction.K second(ksIN Y t ea (gx eb) A B) : LAction Action)) :
    Concl trP.erase t A B (com3 (gx (hx t ea)) Y A h2(cIN (ksIN Y t ea (gx eb) A B) A B (gx (hx t ea)) Y))
      (pub "Init") (pub "NAXOS_C") i1 := by
  have hXn : IsNormal sig (gx (hx t ea)) := nG (nHx he.1 hla.1)
  have hcomN := nCom3 hXn hYn hA hnc
  have hne : ¬ (pub "Respo" = pub "Init") := pub_ne (by decide)
  -- a session that accepted the same key revealed it: the test session or a matching one
  have hrevR : (revLabel (node "second" [node "h" [⟪Y ^ₜ ea, gx eb ^ₜ hx t ea, Y ^ₜ hx t ea, A, B, gx (hx t ea), Y,
      pub "NAXOS_C"⟫]])).IsCorrupt trP.erase →
      Concl trP.erase t A B (com3 (gx (hx t ea)) Y A h2(cIN (ksIN Y t ea (gx eb) A B) A B (gx (hx t ea)) Y))
        (pub "Init") (pub "NAXOS_C") i1 := by
    rintro ⟨s', i, j, hi, hj⟩
    by_cases hst : s' = t
    · subst hst; exact .inl ⟨i, hi⟩
    obtain ⟨-, sid, hS, hsh⟩ := acc_sid hinv hj
    rcases hsh with ⟨A1, B1, ea1, eb1, Y1, rfl, hk1, -⟩ | ⟨A1, B1, ea1, eb1, Y1, rfl, hk1, -⟩ |
      ⟨B1, A1, eb1, ea1, X1, rfl, hk1, he1, -⟩ | ⟨B1, A1, eb1, ea1, X1, rfl, hk1, -⟩
    · unfold ksIN at hk1
      obtain ⟨-, -, -, -, -, h6, -, -⟩ := tuple8_inj (key_x hk1)
      exact (hst (hx_inj (gx_inj hbd (da_hx _ _) (da_hx _ _) h6)).1.symm).elim
    · unfold ksID at hk1; exact (t8_ne_t6 (key_x hk1)).elim
    · -- a responder with the same key: a matching session
      unfold ksRN at hk1
      have hxx := key_x hk1
      obtain ⟨-, -, -, rfl, rfl, hX1, hY1, -⟩ := tuple8_inj hxx
      have hks : ksRN X1 s' eb1 ea1 A B = ksIN Y t ea (gx eb) A B := by unfold ksRN ksIN; rw [hxx]
      rw [hks, ← hX1, ← hY1] at hS
      exact concl_match (match_acc hd hr hlin hinv hj hS hne hcomN he1.2.1) (.inl ⟨i, hi⟩)
    · unfold ksRD at hk1; exact (t8_ne_t6 (key_x hk1)).elim
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  have hk2' : (node "second" [node "h" [⟪Y ^ₜ ea, gx eb ^ₜ hx t ea, Y ^ₜ hx t ea, A, B, gx (hx t ea), Y,
      pub "NAXOS_C"⟫]]).Invariant (trP.prefix i2) := by rw [← key_node]; exact hk2
  rw [ksIN, key_node, gen_corrupt (.inr rfl), hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | hrev
  · exact (show False from hc).elim
  rotate_left
  · exact hrevR hrev
  -- the components of `kstring` are corrupt
  have hYx := comp_corrupt hk2' hc (Y ^ₜ hx t ea) (by simp)
  by_cases h2c : (∃ i5, ActionAt trP.erase i5 (LAction.user (Action.RevealLtk A))) ∧
      ∃ i6, ActionAt trP.erase i6 (LAction.user (Action.RevealEphk t))
  · obtain ⟨⟨i5, h5⟩, ⟨i6, h6⟩⟩ := h2c; exact .inr (.inl ⟨i5, i6, h5, h6⟩)
  have hxc : ¬ ((hx t ea).label trP).IsCorrupt trP.erase := fun h => h2c (hx_revealed he hla h)
  by_cases hm : ∃ ms, Matching trP.erase A B (com3 (gx (hx t ea)) Y A h2(cIN (ksIN Y t ea (gx eb) A B) A B (gx (hx t ea)) Y))
      (pub "Init") (pub "NAXOS_C") ms
  · -- a matching session: a responder of `B` whose half-key is `Y`
    obtain ⟨ms, hmatch⟩ := hm
    refine concl_match hmatch (.inr ?_)
    obtain ⟨i3, mRole, mCom, -, hS3, hne3, hsub, -⟩ := hmatch
    obtain ⟨eb', hY', hlb', hem⟩ : ∃ eb', Y = gx (hx ms eb') ∧ ltkR eb' B (trP.prefix i3) ∧
        ephOk ms (trP.prefix i3) := by
      obtain ⟨ri, hri, hm3, hS⟩ := act_inv hinv hS3
      rcases hS with ⟨-, -, ⟨A2, B2, ea2, p2, h2, -⟩ | ⟨B2, A2, eb2, X2, p2, h2, he2, hlb2, -, -⟩⟩ | ⟨k3, hacts⟩
      · exact absurd (tuple5_inj h2).2.2.2.1 hne3
      · obtain ⟨rfl, -, rfl, -, -⟩ := tuple5_inj h2
        exact ⟨eb2, (sub_Y com2_nu hsub mem_com2_2).symm, hlb2, he2⟩
      · have hacc : ActionAt trP.erase i3 (LAction.user (Action.Accept ms k3)) := ⟨ri, hri, by rw [hacts]; simp⟩
        obtain ⟨-, sid, hS', hsh⟩ := acc_sid hinv hacc
        obtain ⟨-, rfl⟩ := sid_same hinv hS3 hS'
        rcases hsh with ⟨_, _, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩ |
          ⟨B2, A2, eb2, ea2, X2, h2, -, he2, hlb2, -⟩ | ⟨B2, A2, eb2, ea2, X2, h2, -, he2, hlb2, -⟩
        · exact absurd (tuple5_inj h2).2.2.2.1 hne3
        · exact absurd (tuple5_inj h2).2.2.2.1 hne3
        · obtain ⟨rfl, -, rfl, -, -⟩ := tuple5_inj h2
          exact ⟨eb2, (sub_Y com3_nu hsub mem_com3_2).symm, hlb2, he2⟩
        · obtain ⟨rfl, -, rfl, -, -⟩ := tuple5_inj h2
          exact ⟨eb2, (sub_Y com3_nu hsub mem_com3_2).symm, hlb2, he2⟩
    rw [hY'] at hYx
    rcases dh_corrupt hbd (da_hx _ _) (da_hx _ _) hYx with h' | h'
    · exact (hxc h').elim
    · obtain ⟨⟨i5, h5⟩, ⟨i6, h6⟩⟩ := hx_revealed hem hlb' h'
      exact ⟨i5, i6, h5, h6⟩
  -- no matching session: the confirmation the test session received is not an honest one
  have hno : ∀ ms, ¬ Matching trP.erase A B (com3 (gx (hx t ea)) Y A h2(cIN (ksIN Y t ea (gx eb) A B) A B (gx (hx t ea)) Y))
      (pub "Init") (pub "NAXOS_C") ms := fun ms h => hm ⟨ms, h⟩
  rcases hmac with hp | hh
  · -- its arguments were publishable when the test session accepted
    have hp' := tuple_args_publishableAC sig_knownAC rfl hp (by simp) _ (List.mem_cons_self ..)
    have hc1 := corrupt_of_canFlow hp'.2
    rw [ksIN, eh, efirst, gen_corrupt (.inl rfl), hash_label] at hc1
    simp only [Label.isCorrupt_join] at hc1
    rcases hc1 with (hc1 | hc1) | hrev1
    · exact (show False from hc1).elim
    · have h' := tuple_corruptAC sig_knownAC rfl hc1 (gx eb ^ₜ hx t ea) (by simp)
      rcases dh_corrupt hbd (da_hx _ _) (da_fresh hbd hlb.1) h' with h' | h'
      · exact (h2c (hx_revealed_at he hla h')).elim
      · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hlb h'
        exact concl_nomatch hno hc hlt
    · exact hrevR ((revLabel _).isCorrupt_mono _ _ (prefix_erase_le trP i1) hrev1)
  · rcases hh with ⟨q, s0, B0, A0, X0, Y0, hq, k0, hx0⟩ | ⟨q, s0, B0, A0, X0, Y0, hq, k0, d0, hx0⟩ |
      ⟨q, s0, A0, B0, X0, Y0, p0, hq⟩
    · -- a responder's confirmation: a matching session
      unfold cRN at hx0
      obtain ⟨-, -, rfl, rfl, rfl, rfl, -⟩ := tuple7_inj hx0
      have hq' := lift_at hq
      obtain ⟨hfq, hq1⟩ := first_pos hinv hq'
      refine (hno s0 (match_r1 hd hr hlin hinv hq' hXn hYn hA hnc ?_)).elim
      intro c k0 sid hc0 hS0
      obtain ⟨-, sid', hS', hsh⟩ := acc_sid hinv hc0
      obtain ⟨-, rfl⟩ := sid_same hinv hS0 hS'
      rcases hsh with ⟨A1, B1, ea1, eb1, Y1, -, -, -, -, -, -, -, -, -, -, -, t1, hft, hg⟩ |
        ⟨A1, B1, ea1, eb1, Y1, -, -, -, -, -, -, -, -, -, -, -, t1, hft, hg⟩ |
        ⟨B1, A1, eb1, ea1, X1, rfl, -, he1, hlb1, hla1, -, -, -, -, -, ⟨t1, hft, hg⟩, -⟩ |
        ⟨B1, A1, eb1, ea1, X1, -, -, -, -, -, -, -, -, -, -, ⟨t1, hft, hg⟩, -⟩
      · exact absurd (tuple5_inj (same_first hinv hft (lift_at hg) hq' hfq hq1)).2.2.2.1 (pub_ne (by decide))
      · exact absurd (tuple5_inj (same_first hinv hft (lift_at hg) hq' hfq hq1)).2.2.2.1 (pub_ne (by decide))
      · obtain ⟨rfl, rfl, h3, -, -⟩ := tuple5_inj (same_first hinv hft (lift_at hg) hq' hfq hq1)
        obtain ⟨rfl, hY1⟩ := com2_inj h3
        obtain rfl := ltk_unique hres hlb1 hlb
        obtain ⟨l, rfl, hla1'⟩ := pk_honest hinv hres hHA hla1
        obtain rfl := ltk_unique hres hla hla1'
        rw [ksRN_eq hbd hlb.1 hla.1, ← hY1]
        exact ⟨rfl, he1.2.1⟩
      · exact absurd (tuple5_inj (same_first hinv hft (lift_at hg) hq' hfq hq1)).2.2.2.2 (pub_ne (by decide))
    · unfold cRN at hx0; exact (t7_ne_t8 hx0).elim
    · -- an initiator's confirmation has the tag `I`
      exfalso
      have hq' := lift_at hq
      obtain ⟨ri, hri, hm0, hS⟩ := act_inv hinv hq'
      rcases hS with ⟨-, -, ⟨_, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩⟩ | ⟨k3, hacts⟩
      · exact pair_ne_com3 ((tuple5_inj h2).2.2.1.symm.trans (com3_def _ _ _ _))
      · exact pub_ne (by decide) (tuple5_inj h2).2.2.2.1
      · have hacc : ActionAt trP.erase q (LAction.user (Action.Accept s0 k3)) := ⟨ri, hri, by rw [hacts]; simp⟩
        obtain ⟨-, sid, hS', hsh⟩ := acc_sid hinv hacc
        obtain ⟨-, rfl⟩ := sid_same hinv hq' hS'
        rcases hsh with ⟨_, _, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩
        · have h3 := (com3_inj ((com3_def _ _ _ _).symm.trans (tuple5_inj h2).2.2.1)).2.2.2
          exact pub_ne (by decide) (tuple7_inj (h2_inj h3)).2.1
        · have h3 := (com3_inj ((com3_def _ _ _ _).symm.trans (tuple5_inj h2).2.2.1)).2.2.2
          exact t7_ne_t8 (h2_inj h3)
        · exact pub_ne (by decide) (tuple5_inj h2).2.2.2.1
        · exact pub_ne (by decide) (tuple5_inj h2).2.2.2.1

/-- A matching session of an initiator's test session: a responder of `B` whose half-key is `Y`. -/
theorem match_resp_Y {trP : ProofTrace} (hinv : trP.Invariant) {A B X Y A' c proto ms mRole mCom : Bytes} {i3 : Nat}
    (hS3 : ActionAt trP.erase i3 (LAction.user (Action.Sid ms ⟪B, A, mCom, mRole, proto⟫)))
    (hne3 : ¬mRole = pub "Init")
    (hsub : (∃ rest, IsNormal sig rest ∧ add(mCom, rest) = com3 X Y A' c) ∨ mCom = com3 X Y A' c) :
    ∃ eb', Y = gx (hx ms eb') ∧ ltkR eb' B (trP.prefix i3) ∧ ephOk ms (trP.prefix i3) := by
  obtain ⟨ri, hri, hm3, hS⟩ := act_inv hinv hS3
  rcases hS with ⟨-, -, ⟨A2, B2, ea2, p2, h2, -⟩ | ⟨B2, A2, eb2, X2, p2, h2, he2, hlb2, -, -⟩⟩ | ⟨k3, hacts⟩
  · exact absurd (tuple5_inj h2).2.2.2.1 hne3
  · obtain ⟨rfl, -, rfl, -, -⟩ := tuple5_inj h2
    exact ⟨eb2, (sub_Y com2_nu hsub mem_com2_2).symm, hlb2, he2⟩
  · have hacc : ActionAt trP.erase i3 (LAction.user (Action.Accept ms k3)) := ⟨ri, hri, by rw [hacts]; simp⟩
    obtain ⟨-, sid, hS', hsh⟩ := acc_sid hinv hacc
    obtain ⟨-, rfl⟩ := sid_same hinv hS3 hS'
    rcases hsh with ⟨_, _, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩ |
      ⟨B2, A2, eb2, ea2, X2, h2, -, he2, hlb2, -⟩ | ⟨B2, A2, eb2, ea2, X2, h2, -, he2, hlb2, -⟩
    · exact absurd (tuple5_inj h2).2.2.2.1 hne3
    · exact absurd (tuple5_inj h2).2.2.2.1 hne3
    · obtain ⟨rfl, -, rfl, -, -⟩ := tuple5_inj h2
      exact ⟨eb2, (sub_Y com3_nu hsub mem_com3_2).symm, hlb2, he2⟩
    · obtain ⟨rfl, -, rfl, -, -⟩ := tuple5_inj h2
      exact ⟨eb2, (sub_Y com3_nu hsub mem_com3_2).symm, hlb2, he2⟩

/-- A matching session of a responder's test session: an initiator of `B` whose half-key is `X`. -/
theorem match_init_X {trP : ProofTrace} (hinv : trP.Invariant) {A B X Y A' c proto ms mRole mCom : Bytes} {i3 : Nat}
    (hS3 : ActionAt trP.erase i3 (LAction.user (Action.Sid ms ⟪B, A, mCom, mRole, proto⟫)))
    (hne3 : ¬mRole = pub "Respo")
    (hsub : (∃ rest, IsNormal sig rest ∧ add(mCom, rest) = com3 X Y A' c) ∨ mCom = com3 X Y A' c) :
    ∃ ea', X = gx (hx ms ea') ∧ ltkR ea' B (trP.prefix i3) ∧ ephOk ms (trP.prefix i3) := by
  obtain ⟨ri, hri, hm3, hS⟩ := act_inv hinv hS3
  rcases hS with ⟨-, -, ⟨A2, B2, ea2, p2, h2, he2, hla2⟩ | ⟨B2, A2, eb2, X2, p2, h2, -⟩⟩ | ⟨k3, hacts⟩
  · obtain ⟨rfl, -, rfl, -, -⟩ := tuple5_inj h2
    exact ⟨ea2, (sub_X pair_nu hsub (by rw [pair_flat]; simp)).symm, hla2, he2⟩
  · exact absurd (tuple5_inj h2).2.2.2.1 hne3
  · have hacc : ActionAt trP.erase i3 (LAction.user (Action.Accept ms k3)) := ⟨ri, hri, by rw [hacts]; simp⟩
    obtain ⟨-, sid, hS', hsh⟩ := acc_sid hinv hacc
    obtain ⟨-, rfl⟩ := sid_same hinv hS3 hS'
    rcases hsh with ⟨A2, B2, ea2, eb2, Y2, h2, -, he2, hla2, -⟩ | ⟨A2, B2, ea2, eb2, Y2, h2, -, he2, hla2, -⟩ |
      ⟨_, _, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩
    · obtain ⟨rfl, -, rfl, -, -⟩ := tuple5_inj h2
      exact ⟨ea2, (sub_X com3_nu hsub mem_com3_1).symm, hla2, he2⟩
    · obtain ⟨rfl, -, rfl, -, -⟩ := tuple5_inj h2
      exact ⟨ea2, (sub_X com3_nu hsub mem_com3_1).symm, hla2, he2⟩
    · exact absurd (tuple5_inj h2).2.2.2.1 hne3
    · exact absurd (tuple5_inj h2).2.2.2.1 hne3

/-- An initiator's honest confirmation `h2(x)` in the test's identifier: its acceptance, with the
    identifier `sidOf x`. -/
theorem honest_init {trP : ProofTrace} (hinv : trP.Invariant) {x s0 A0 B0 X0 Y0 p0 : Bytes} {q : Nat}
    (hq : ActionAt trP.erase q (LAction.user (Action.Sid s0 ⟪A0, B0, com3 X0 Y0 A0 h2(x), pub "Init", p0⟫))) :
    ∃ k3, ActionAt trP.erase q (LAction.user (Action.Accept s0 k3)) ∧ ((∃ sid, sessIN s0 sid k3 (trP.prefix q) ∧
      sid = ⟪A0, B0, com3 X0 Y0 A0 h2(x), pub "Init", p0⟫) ∨ (∃ sid, sessID s0 sid k3 (trP.prefix q) ∧
      sid = ⟪A0, B0, com3 X0 Y0 A0 h2(x), pub "Init", p0⟫)) := by
  obtain ⟨ri, hri, hm0, hS⟩ := act_inv hinv hq
  rcases hS with ⟨-, -, ⟨_, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩⟩ | ⟨k3, hacts⟩
  · exact (pair_ne_com3 (tuple5_inj h2).2.2.1.symm).elim
  · exact (pub_ne (by decide) (tuple5_inj h2).2.2.2.1).elim
  · have hacc : ActionAt trP.erase q (LAction.user (Action.Accept s0 k3)) := ⟨ri, hri, by rw [hacts]; simp⟩
    obtain ⟨-, sid, hS', hsh⟩ := acc_sid hinv hacc
    obtain ⟨-, rfl⟩ := sid_same hinv hq hS'
    rcases hsh with h | h | ⟨_, _, _, _, _, h2, -⟩ | ⟨_, _, _, _, _, h2, -⟩
    · exact ⟨k3, hacc, .inl ⟨_, h, rfl⟩⟩
    · exact ⟨k3, hacc, .inr ⟨_, h, rfl⟩⟩
    · exact (pub_ne (by decide) (tuple5_inj h2).2.2.2.1).elim
    · exact (pub_ne (by decide) (tuple5_inj h2).2.2.2.1).elim

/-! ### A DHKEA initiator's test session -/

theorem concl_ID (hbd : BytesDisjoint) (hd : TraceDisjoint Fact Action) {trP : ProofTrace}
    (hr : trP.erase.Reachable transition) (hlin : Linear Action trP.erase) (hinv : trP.Invariant)
    (hres : Restrictions trP.erase) {t A B ea eb Y : Bytes} {i1 i2 iA : Nat}
    (hHA : ActionAt trP.erase iA (LAction.user (Action.Honest A)))
    (he : ephOk t (trP.prefix i1)) (hla : ltkR ea A (trP.prefix i1)) (hlb : ltkR eb B (trP.prefix i1))
    (hA : isPub A = true) (hYn : IsNormal sig Y)
    (hmac : confOk (cRD (ksID Y t ea A B) (gx eb ^ₜ hx t ea) A B (gx (hx t ea)) Y) (trP.prefix i1))
    (hnc : IsNormal sig h2(cID (ksID Y t ea A B) (Y ^ₜ ea) A B (gx (hx t ea)) Y))
    (hK : ActionAt trP.erase i2 (LAction.K second(ksID Y t ea A B) : LAction Action)) :
    Concl trP.erase t A B (com3 (gx (hx t ea)) Y A h2(cID (ksID Y t ea A B) (Y ^ₜ ea) A B (gx (hx t ea)) Y))
      (pub "Init") (pub "DHKEA") i1 := by
  have hXn : IsNormal sig (gx (hx t ea)) := nG (nHx he.1 hla.1)
  have hcomN := nCom3 hXn hYn hA hnc
  have hne : ¬ (pub "Respo" = pub "Init") := pub_ne (by decide)
  have hrevR : (revLabel (node "second" [node "h" [⟪Y ^ₜ hx t ea, A, B, gx (hx t ea), Y, pub "DHKEA"⟫]])).IsCorrupt
      trP.erase →
      Concl trP.erase t A B (com3 (gx (hx t ea)) Y A h2(cID (ksID Y t ea A B) (Y ^ₜ ea) A B (gx (hx t ea)) Y))
        (pub "Init") (pub "DHKEA") i1 := by
    rintro ⟨s', i, j, hi, hj⟩
    by_cases hst : s' = t
    · subst hst; exact .inl ⟨i, hi⟩
    obtain ⟨-, sid, hS, hsh⟩ := acc_sid hinv hj
    rcases hsh with ⟨A1, B1, ea1, eb1, Y1, rfl, hk1, -⟩ | ⟨A1, B1, ea1, eb1, Y1, rfl, hk1, -⟩ |
      ⟨B1, A1, eb1, ea1, X1, rfl, hk1, -⟩ | ⟨B1, A1, eb1, ea1, X1, rfl, hk1, he1, -, hla1, -⟩
    · unfold ksIN at hk1; exact (t8_ne_t6 (key_x hk1).symm).elim
    · unfold ksID at hk1
      obtain ⟨-, -, -, h4, -, -⟩ := tuple6_inj (key_x hk1)
      exact (hst (hx_inj (gx_inj hbd (da_hx _ _) (da_hx _ _) h4)).1.symm).elim
    · unfold ksRN at hk1; exact (t8_ne_t6 (key_x hk1).symm).elim
    · -- a responder with the same key: a matching session
      unfold ksRD at hk1
      have hxx := key_x hk1
      obtain ⟨-, rfl, rfl, hX1, hY1, -⟩ := tuple6_inj hxx
      have hks : ksRD X1 s' eb1 A B = ksID Y t ea A B := by unfold ksRD ksID; rw [hxx]
      obtain ⟨l, hl, hla1'⟩ := pk_honest hinv hres hHA hla1
      obtain rfl := ltk_unique hres hla hla1'
      have hdd : gx ea1 ^ₜ hx s' eb1 = Y ^ₜ ea := by
        rw [hl, hY1, dh_comm hbd (da_fresh hbd hla.1) (da_hx s' eb1)]
      rw [hks, hdd, ← hX1, ← hY1] at hS
      exact concl_match (match_acc hd hr hlin hinv hj hS hne hcomN he1.2.1) (.inl ⟨i, hi⟩)
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  have hk2' : (node "second" [node "h" [⟪Y ^ₜ hx t ea, A, B, gx (hx t ea), Y, pub "DHKEA"⟫]]).Invariant
      (trP.prefix i2) := by rw [← key_node]; exact hk2
  rw [ksID, key_node, gen_corrupt (.inr rfl), hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | hrev
  · exact (show False from hc).elim
  rotate_left
  · exact hrevR hrev
  have hYx := comp_corrupt hk2' hc (Y ^ₜ hx t ea) (by simp)
  by_cases h2c : (∃ i5, ActionAt trP.erase i5 (LAction.user (Action.RevealLtk A))) ∧
      ∃ i6, ActionAt trP.erase i6 (LAction.user (Action.RevealEphk t))
  · obtain ⟨⟨i5, h5⟩, ⟨i6, h6⟩⟩ := h2c; exact .inr (.inl ⟨i5, i6, h5, h6⟩)
  have hxc : ¬ ((hx t ea).label trP).IsCorrupt trP.erase := fun h => h2c (hx_revealed he hla h)
  by_cases hm : ∃ ms, Matching trP.erase A B (com3 (gx (hx t ea)) Y A h2(cID (ksID Y t ea A B) (Y ^ₜ ea) A B
      (gx (hx t ea)) Y)) (pub "Init") (pub "DHKEA") ms
  · obtain ⟨ms, hmatch⟩ := hm
    refine concl_match hmatch (.inr ?_)
    obtain ⟨i3, mRole, mCom, -, hS3, hne3, hsub, -⟩ := hmatch
    obtain ⟨eb', hY', hlb', hem⟩ := match_resp_Y hinv hS3 hne3 hsub
    rw [hY'] at hYx
    rcases dh_corrupt hbd (da_hx _ _) (da_hx _ _) hYx with h' | h'
    · exact (hxc h').elim
    · obtain ⟨⟨i5, h5⟩, ⟨i6, h6⟩⟩ := hx_revealed hem hlb' h'
      exact ⟨i5, i6, h5, h6⟩
  have hno : ∀ ms, ¬ Matching trP.erase A B (com3 (gx (hx t ea)) Y A h2(cID (ksID Y t ea A B) (Y ^ₜ ea) A B
      (gx (hx t ea)) Y)) (pub "Init") (pub "DHKEA") ms := fun ms h => hm ⟨ms, h⟩
  rcases hmac with hp | hh
  · -- its arguments were publishable when the test session accepted: `KB^x` was
    have hp' := tuple_args_publishableAC sig_knownAC rfl hp (by simp) (gx eb ^ₜ hx t ea) (by simp)
    have h' := corrupt_of_canFlow hp'.2
    rcases dh_corrupt hbd (da_hx _ _) (da_fresh hbd hlb.1) h' with h' | h'
    · exact (h2c (hx_revealed_at he hla h')).elim
    · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hlb h'
      exact concl_nomatch hno hc hlt
  · rcases hh with ⟨q, s0, B0, A0, X0, Y0, hq, k0, hx0⟩ | ⟨q, s0, B0, A0, X0, Y0, hq, k0, d0, hx0⟩ |
      ⟨q, s0, A0, B0, X0, Y0, p0, hq⟩
    · unfold cRD at hx0; exact (t7_ne_t8 hx0.symm).elim
    · -- a responder's confirmation: a matching session
      unfold cRD at hx0
      obtain ⟨-, -, -, rfl, rfl, rfl, rfl, -⟩ := tuple8_inj hx0
      have hq' := lift_at hq
      obtain ⟨hfq, hq1⟩ := first_pos hinv hq'
      refine (hno s0 (match_r1 hd hr hlin hinv hq' hXn hYn hA hnc ?_)).elim
      intro c k0 sid hc0 hS0
      obtain ⟨-, sid', hS', hsh⟩ := acc_sid hinv hc0
      obtain ⟨-, rfl⟩ := sid_same hinv hS0 hS'
      rcases hsh with ⟨A1, B1, ea1, eb1, Y1, -, -, -, -, -, -, -, -, -, -, -, t1, hft, hg⟩ |
        ⟨A1, B1, ea1, eb1, Y1, -, -, -, -, -, -, -, -, -, -, -, t1, hft, hg⟩ |
        ⟨B1, A1, eb1, ea1, X1, -, -, -, -, -, -, -, -, -, -, ⟨t1, hft, hg⟩, -⟩ |
        ⟨B1, A1, eb1, ea1, X1, rfl, -, he1, hlb1, hla1, -, -, -, -, -, ⟨t1, hft, hg⟩, -⟩
      · exact absurd (tuple5_inj (same_first hinv hft (lift_at hg) hq' hfq hq1)).2.2.2.1 (pub_ne (by decide))
      · exact absurd (tuple5_inj (same_first hinv hft (lift_at hg) hq' hfq hq1)).2.2.2.1 (pub_ne (by decide))
      · exact absurd (tuple5_inj (same_first hinv hft (lift_at hg) hq' hfq hq1)).2.2.2.2 (pub_ne (by decide))
      · obtain ⟨rfl, rfl, h3, -, -⟩ := tuple5_inj (same_first hinv hft (lift_at hg) hq' hfq hq1)
        obtain ⟨rfl, hY1⟩ := com2_inj h3
        obtain ⟨l, hl, hla1'⟩ := pk_honest hinv hres hHA hla1
        obtain rfl := ltk_unique hres hla hla1'
        have hdd : gx ea1 ^ₜ hx s0 eb1 = Y ^ₜ ea := by
          rw [hl, ← hY1, dh_comm hbd (da_fresh hbd hla.1) (da_hx s0 eb1)]
        rw [ksRD_eq hbd, hdd, ← hY1]
        exact ⟨rfl, he1.2.1⟩
    · -- an initiator's confirmation has the tag `I`
      exfalso
      obtain ⟨k3, -, ⟨sid, ⟨_, _, _, _, _, rfl, -⟩, h2⟩ | ⟨sid, ⟨_, _, _, _, _, rfl, -⟩, h2⟩⟩ :=
        honest_init hinv (lift_at hq)
      · exact t7_ne_t8 (h2_inj (com3_inj (tuple5_inj h2).2.2.1).2.2.2)
      · exact pub_ne (by decide) (tuple8_inj (h2_inj (com3_inj (tuple5_inj h2).2.2.1).2.2.2)).2.2.1

/-- An honest initiator's NAXOS-C confirmation `h2(cIN ks A B X Y)` in an identifier: that identifier is
    `⟪A, B, com3 X Y A h2(cIN ks A B X Y), "Init", "NAXOS_C"⟫`, of an acceptance. -/
theorem honest_init_N {trP : ProofTrace} (hinv : trP.Invariant) {ks A B X Y s0 A0 B0 X0 Y0 p0 : Bytes} {q : Nat}
    (hq : ActionAt trP.erase q (LAction.user (Action.Sid s0 ⟪A0, B0, com3 X0 Y0 A0 h2(cIN ks A B X Y), pub "Init", p0⟫))) :
    ∃ k3, ActionAt trP.erase q (LAction.user (Action.Accept s0 k3)) ∧ s0.Invariant (trP.prefix q) ∧
      ActionAt trP.erase q (LAction.user (Action.Sid s0 ⟪A, B, com3 X Y A h2(cIN ks A B X Y), pub "Init",
        pub "NAXOS_C"⟫)) := by
  obtain ⟨k3, hacc, ⟨sid, ⟨A1, B1, ea1, eb1, Y1, rfl, -, he1, -⟩, h2⟩ | ⟨sid, ⟨A1, B1, ea1, eb1, Y1, rfl, -⟩, h2⟩⟩ :=
    honest_init hinv hq
  · obtain ⟨hA, hB, h3, -, hp⟩ := tuple5_inj h2
    obtain ⟨hX, hY, -, hc⟩ := com3_inj h3
    obtain ⟨-, -, hA', hB', hX', hY', -⟩ := tuple7_inj (h2_inj hc)
    refine ⟨k3, hacc, he1.2.1, ?_⟩
    rw [← hA, ← hB, ← hX, ← hY, ← hp, hA', hB', hX', hY'] at hq
    exact hq
  · obtain ⟨-, -, h3, -, -⟩ := tuple5_inj h2
    exact (t7_ne_t8 (h2_inj (com3_inj h3).2.2.2).symm).elim

/-- As `honest_init_N`, for DHKEA. -/
theorem honest_init_D {trP : ProofTrace} (hinv : trP.Invariant) {ks d A B X Y s0 A0 B0 X0 Y0 p0 : Bytes} {q : Nat}
    (hq : ActionAt trP.erase q (LAction.user (Action.Sid s0 ⟪A0, B0, com3 X0 Y0 A0 h2(cID ks d A B X Y), pub "Init",
      p0⟫))) :
    ∃ k3, ActionAt trP.erase q (LAction.user (Action.Accept s0 k3)) ∧ s0.Invariant (trP.prefix q) ∧
      ActionAt trP.erase q (LAction.user (Action.Sid s0 ⟪A, B, com3 X Y A h2(cID ks d A B X Y), pub "Init",
        pub "DHKEA"⟫)) := by
  obtain ⟨k3, hacc, ⟨sid, ⟨A1, B1, ea1, eb1, Y1, rfl, -⟩, h2⟩ | ⟨sid, ⟨A1, B1, ea1, eb1, Y1, rfl, -, he1, -⟩, h2⟩⟩ :=
    honest_init hinv hq
  · obtain ⟨-, -, h3, -, -⟩ := tuple5_inj h2
    exact (t7_ne_t8 (h2_inj (com3_inj h3).2.2.2)).elim
  · obtain ⟨hA, hB, h3, -, hp⟩ := tuple5_inj h2
    obtain ⟨hX, hY, -, hc⟩ := com3_inj h3
    obtain ⟨-, -, -, hA', hB', hX', hY', -⟩ := tuple8_inj (h2_inj hc)
    refine ⟨k3, hacc, he1.2.1, ?_⟩
    rw [← hA, ← hB, ← hX, ← hY, ← hp, hA', hB', hX', hY'] at hq
    exact hq

/-! ### A NAXOS-C responder's test session -/

theorem concl_RN (hbd : BytesDisjoint) (hd : TraceDisjoint Fact Action) {trP : ProofTrace}
    (hr : trP.erase.Reachable transition) (hlin : Linear Action trP.erase) (hinv : trP.Invariant)
    {t R I eb ea X : Bytes} {i1 i2 : Nat}
    (he : ephOk t (trP.prefix i1)) (hlb : ltkR eb R (trP.prefix i1)) (hla : ltkR ea I (trP.prefix i1))
    (hI : isPub I = true) (hXn : IsNormal sig X)
    (hmac : confOk (cIN (ksRN X t eb (gx ea) I R) I R X (gx (hx t eb))) (trP.prefix i1))
    (hnc : IsNormal sig h2(cIN (ksRN X t eb (gx ea) I R) I R X (gx (hx t eb))))
    (hK : ActionAt trP.erase i2 (LAction.K second(ksRN X t eb (gx ea) I R) : LAction Action)) :
    Concl trP.erase t R I (com3 X (gx (hx t eb)) I h2(cIN (ksRN X t eb (gx ea) I R) I R X (gx (hx t eb))))
      (pub "Respo") (pub "NAXOS_C") i1 := by
  have hYn : IsNormal sig (gx (hx t eb)) := nG (nHx he.1 hlb.1)
  have hcomN := nCom3 hXn hYn hI hnc
  have hne : ¬ (pub "Init" = pub "Respo") := pub_ne (by decide)
  have hrevR : (revLabel (node "second" [node "h" [⟪gx ea ^ₜ hx t eb, X ^ₜ eb, X ^ₜ hx t eb, I, R, X, gx (hx t eb),
      pub "NAXOS_C"⟫]])).IsCorrupt trP.erase →
      Concl trP.erase t R I (com3 X (gx (hx t eb)) I h2(cIN (ksRN X t eb (gx ea) I R) I R X (gx (hx t eb))))
        (pub "Respo") (pub "NAXOS_C") i1 := by
    rintro ⟨s', i, j, hi, hj⟩
    by_cases hst : s' = t
    · subst hst; exact .inl ⟨i, hi⟩
    obtain ⟨-, sid, hS, hsh⟩ := acc_sid hinv hj
    rcases hsh with ⟨A1, B1, ea1, eb1, Y1, rfl, hk1, he1, -⟩ | ⟨A1, B1, ea1, eb1, Y1, rfl, hk1, -⟩ |
      ⟨B1, A1, eb1, ea1, X1, rfl, hk1, -⟩ | ⟨B1, A1, eb1, ea1, X1, rfl, hk1, -⟩
    · -- an initiator with the same key: a matching session
      unfold ksIN at hk1
      have hxx := key_x hk1
      obtain ⟨-, -, -, rfl, rfl, hX1, hY1, -⟩ := tuple8_inj hxx
      have hks : ksIN Y1 s' ea1 eb1 I R = ksRN X t eb (gx ea) I R := by unfold ksIN ksRN; rw [hxx]
      rw [hks, ← hX1, ← hY1] at hS
      exact concl_match (match_acc hd hr hlin hinv hj hS hne hcomN he1.2.1) (.inl ⟨i, hi⟩)
    · unfold ksID at hk1; exact (t8_ne_t6 (key_x hk1)).elim
    · unfold ksRN at hk1
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := tuple8_inj (key_x hk1)
      exact (hst (hx_inj (gx_inj hbd (da_hx _ _) (da_hx _ _) h7)).1.symm).elim
    · unfold ksRD at hk1; exact (t8_ne_t6 (key_x hk1)).elim
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  have hk2' : (node "second" [node "h" [⟪gx ea ^ₜ hx t eb, X ^ₜ eb, X ^ₜ hx t eb, I, R, X, gx (hx t eb),
      pub "NAXOS_C"⟫]]).Invariant (trP.prefix i2) := by rw [← key_node]; exact hk2
  rw [ksRN, key_node, gen_corrupt (.inr rfl), hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | hrev
  · exact (show False from hc).elim
  rotate_left
  · exact hrevR hrev
  have hXy := comp_corrupt hk2' hc (X ^ₜ hx t eb) (by simp)
  by_cases h2c : (∃ i5, ActionAt trP.erase i5 (LAction.user (Action.RevealLtk R))) ∧
      ∃ i6, ActionAt trP.erase i6 (LAction.user (Action.RevealEphk t))
  · obtain ⟨⟨i5, h5⟩, ⟨i6, h6⟩⟩ := h2c; exact .inr (.inl ⟨i5, i6, h5, h6⟩)
  have hxc : ¬ ((hx t eb).label trP).IsCorrupt trP.erase := fun h => h2c (hx_revealed he hlb h)
  by_cases hm : ∃ ms, Matching trP.erase R I (com3 X (gx (hx t eb)) I h2(cIN (ksRN X t eb (gx ea) I R) I R X
      (gx (hx t eb)))) (pub "Respo") (pub "NAXOS_C") ms
  · obtain ⟨ms, hmatch⟩ := hm
    refine concl_match hmatch (.inr ?_)
    obtain ⟨i3, mRole, mCom, -, hS3, hne3, hsub, -⟩ := hmatch
    obtain ⟨ea', hX', hla', hem⟩ := match_init_X hinv hS3 hne3 hsub
    rw [hX'] at hXy
    rcases dh_corrupt hbd (da_hx _ _) (da_hx _ _) hXy with h' | h'
    · exact (hxc h').elim
    · obtain ⟨⟨i5, h5⟩, ⟨i6, h6⟩⟩ := hx_revealed hem hla' h'
      exact ⟨i5, i6, h5, h6⟩
  have hno : ∀ ms, ¬ Matching trP.erase R I (com3 X (gx (hx t eb)) I h2(cIN (ksRN X t eb (gx ea) I R) I R X
      (gx (hx t eb)))) (pub "Respo") (pub "NAXOS_C") ms := fun ms h => hm ⟨ms, h⟩
  rcases hmac with hp | hh
  · have hp' := tuple_args_publishableAC sig_knownAC rfl hp (by simp) _ (List.mem_cons_self ..)
    have hc1 := corrupt_of_canFlow hp'.2
    rw [ksRN, eh, efirst, gen_corrupt (.inl rfl), hash_label] at hc1
    simp only [Label.isCorrupt_join] at hc1
    rcases hc1 with (hc1 | hc1) | hrev1
    · exact (show False from hc1).elim
    · have h' := tuple_corruptAC sig_knownAC rfl hc1 (gx ea ^ₜ hx t eb) (by simp)
      rcases dh_corrupt hbd (da_hx _ _) (da_fresh hbd hla.1) h' with h' | h'
      · exact (h2c (hx_revealed_at he hlb h')).elim
      · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hla h'
        exact concl_nomatch hno hc hlt
    · exact hrevR ((revLabel _).isCorrupt_mono _ _ (prefix_erase_le trP i1) hrev1)
  · rcases hh with ⟨q, s0, B0, A0, X0, Y0, hq, k0, hx0⟩ | ⟨q, s0, B0, A0, X0, Y0, hq, k0, d0, hx0⟩ |
      ⟨q, s0, A0, B0, X0, Y0, p0, hq⟩
    · unfold cIN at hx0; exact (pub_ne (by decide) (tuple7_inj hx0).2.1).elim
    · unfold cIN at hx0; exact (t7_ne_t8 hx0).elim
    · -- an initiator's confirmation: a matching session
      obtain ⟨k3, hacc, he3, hq'⟩ := honest_init_N hinv (lift_at hq)
      exact (hno s0 (match_acc hd hr hlin hinv hacc hq' hne hcomN he3)).elim

/-! ### A DHKEA responder's test session -/

theorem concl_RD (hbd : BytesDisjoint) (hd : TraceDisjoint Fact Action) {trP : ProofTrace}
    (hr : trP.erase.Reachable transition) (hlin : Linear Action trP.erase) (hinv : trP.Invariant)
    (hres : Restrictions trP.erase) {t R I eb ea X : Bytes} {i1 i2 : Nat}
    (he : ephOk t (trP.prefix i1)) (hlb : ltkR eb R (trP.prefix i1)) (hla : ltkR ea I (trP.prefix i1))
    (hI : isPub I = true) (hXn : IsNormal sig X)
    (hmac : confOk (cID (ksRD X t eb I R) (gx ea ^ₜ hx t eb) I R X (gx (hx t eb))) (trP.prefix i1))
    (hnc : IsNormal sig h2(cID (ksRD X t eb I R) (gx ea ^ₜ hx t eb) I R X (gx (hx t eb))))
    (hK : ActionAt trP.erase i2 (LAction.K second(ksRD X t eb I R) : LAction Action)) :
    Concl trP.erase t R I (com3 X (gx (hx t eb)) I h2(cID (ksRD X t eb I R) (gx ea ^ₜ hx t eb) I R X (gx (hx t eb))))
      (pub "Respo") (pub "DHKEA") i1 := by
  have hYn : IsNormal sig (gx (hx t eb)) := nG (nHx he.1 hlb.1)
  have hcomN := nCom3 hXn hYn hI hnc
  have hne : ¬ (pub "Init" = pub "Respo") := pub_ne (by decide)
  have hrevR : (revLabel (node "second" [node "h" [⟪X ^ₜ hx t eb, I, R, X, gx (hx t eb), pub "DHKEA"⟫]])).IsCorrupt
      trP.erase →
      Concl trP.erase t R I (com3 X (gx (hx t eb)) I h2(cID (ksRD X t eb I R) (gx ea ^ₜ hx t eb) I R X
        (gx (hx t eb)))) (pub "Respo") (pub "DHKEA") i1 := by
    rintro ⟨s', i, j, hi, hj⟩
    by_cases hst : s' = t
    · subst hst; exact .inl ⟨i, hi⟩
    obtain ⟨-, sid, hS, hsh⟩ := acc_sid hinv hj
    rcases hsh with ⟨A1, B1, ea1, eb1, Y1, rfl, hk1, -⟩ | ⟨A1, B1, ea1, eb1, Y1, rfl, hk1, he1, hla1, -⟩ |
      ⟨B1, A1, eb1, ea1, X1, rfl, hk1, -⟩ | ⟨B1, A1, eb1, ea1, X1, rfl, hk1, -⟩
    · unfold ksIN at hk1; exact (t8_ne_t6 (key_x hk1).symm).elim
    · -- an initiator with the same key: a matching session
      unfold ksID at hk1
      have hxx := key_x hk1
      obtain ⟨-, rfl, rfl, hX1, hY1, -⟩ := tuple6_inj hxx
      have hks : ksID Y1 s' ea1 I R = ksRD X t eb I R := by unfold ksID ksRD; rw [hxx]
      obtain rfl := ltk_unique hres hla hla1
      have hdd : Y1 ^ₜ ea = gx ea ^ₜ hx t eb := by
        rw [← hY1, dh_comm hbd (da_hx t eb) (da_fresh hbd hla.1)]
      rw [hks, hdd, ← hX1, ← hY1] at hS
      exact concl_match (match_acc hd hr hlin hinv hj hS hne hcomN he1.2.1) (.inl ⟨i, hi⟩)
    · unfold ksRN at hk1; exact (t8_ne_t6 (key_x hk1).symm).elim
    · unfold ksRD at hk1
      obtain ⟨-, -, -, -, h5, -⟩ := tuple6_inj (key_x hk1)
      exact (hst (hx_inj (gx_inj hbd (da_hx _ _) (da_hx _ _) h5)).1.symm).elim
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  have hk2' : (node "second" [node "h" [⟪X ^ₜ hx t eb, I, R, X, gx (hx t eb), pub "DHKEA"⟫]]).Invariant
      (trP.prefix i2) := by rw [← key_node]; exact hk2
  rw [ksRD, key_node, gen_corrupt (.inr rfl), hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | hrev
  · exact (show False from hc).elim
  rotate_left
  · exact hrevR hrev
  have hXy := comp_corrupt hk2' hc (X ^ₜ hx t eb) (by simp)
  by_cases h2c : (∃ i5, ActionAt trP.erase i5 (LAction.user (Action.RevealLtk R))) ∧
      ∃ i6, ActionAt trP.erase i6 (LAction.user (Action.RevealEphk t))
  · obtain ⟨⟨i5, h5⟩, ⟨i6, h6⟩⟩ := h2c; exact .inr (.inl ⟨i5, i6, h5, h6⟩)
  have hxc : ¬ ((hx t eb).label trP).IsCorrupt trP.erase := fun h => h2c (hx_revealed he hlb h)
  by_cases hm : ∃ ms, Matching trP.erase R I (com3 X (gx (hx t eb)) I h2(cID (ksRD X t eb I R) (gx ea ^ₜ hx t eb)
      I R X (gx (hx t eb)))) (pub "Respo") (pub "DHKEA") ms
  · obtain ⟨ms, hmatch⟩ := hm
    refine concl_match hmatch (.inr ?_)
    obtain ⟨i3, mRole, mCom, -, hS3, hne3, hsub, -⟩ := hmatch
    obtain ⟨ea', hX', hla', hem⟩ := match_init_X hinv hS3 hne3 hsub
    rw [hX'] at hXy
    rcases dh_corrupt hbd (da_hx _ _) (da_hx _ _) hXy with h' | h'
    · exact (hxc h').elim
    · obtain ⟨⟨i5, h5⟩, ⟨i6, h6⟩⟩ := hx_revealed hem hla' h'
      exact ⟨i5, i6, h5, h6⟩
  have hno : ∀ ms, ¬ Matching trP.erase R I (com3 X (gx (hx t eb)) I h2(cID (ksRD X t eb I R) (gx ea ^ₜ hx t eb)
      I R X (gx (hx t eb)))) (pub "Respo") (pub "DHKEA") ms := fun ms h => hm ⟨ms, h⟩
  rcases hmac with hp | hh
  · have hp' := tuple_args_publishableAC sig_knownAC rfl hp (by simp) (gx ea ^ₜ hx t eb) (by simp)
    have h' := corrupt_of_canFlow hp'.2
    rcases dh_corrupt hbd (da_hx _ _) (da_fresh hbd hla.1) h' with h' | h'
    · exact (h2c (hx_revealed_at he hlb h')).elim
    · obtain ⟨c, hlt, hc⟩ := ltk_corrupted_at hla h'
      exact concl_nomatch hno hc hlt
  · rcases hh with ⟨q, s0, B0, A0, X0, Y0, hq, k0, hx0⟩ | ⟨q, s0, B0, A0, X0, Y0, hq, k0, d0, hx0⟩ |
      ⟨q, s0, A0, B0, X0, Y0, p0, hq⟩
    · unfold cID at hx0; exact (t7_ne_t8 hx0.symm).elim
    · unfold cID at hx0; exact (pub_ne (by decide) (tuple8_inj hx0).2.2.1).elim
    · obtain ⟨k3, hacc, he3, hq'⟩ := honest_init_D hinv (lift_at hq)
      exact (hno s0 (match_acc hd hr hlin hinv hacc hq' hne hcomN he3)).elim

/-- **`eCK_key_secrecy`**, proven with Bob DyLean's methodology: a known session key was revealed by the
    test session or a matching one; or the components of its `kstring` are corrupt, so a matching session's
    ephemeral key and the peer's key were revealed, or the test's own keys, or (without a matching session)
    the confirmation the test session received was not an honest one, so the peer's key was revealed
    before it accepted. -/
theorem eCK_key_secrecy_proof : eCK_key_secrecy := by
  have hbd : BytesDisjoint := bytes_disjoint
  have hd : TraceDisjoint Fact Action := trace_disjoint
  rintro tr h hlin hres i1 i2 i3 i4 test A B k com role proto ⟨⟨⟨⟨hi, hK⟩, hS⟩, hHA⟩, hHB⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  obtain ⟨-, sid, hS', hsh⟩ := acc_sid hinv hi
  obtain ⟨-, hsid⟩ := sid_same hinv hS hS'
  -- the printed statement nests its connectives to the left: from the original's (`Concl`)
  suffices hC' : Concl trP.erase test A B com role proto i1 by
    rcases hC' with h1 | h2 | ⟨ms, i3', mR, mC, hn, ⟨hS1, hne, hsub, hlast⟩, hr⟩ | ⟨hno, i5, h5, hlt⟩
    · exact .inl (.inl (.inl h1))
    · exact .inl (.inl (.inr h2))
    · exact .inl (.inr ⟨ms, i3', mR, mC, hn, ⟨⟨⟨hS1, hne⟩, hsub⟩, hlast⟩, hr⟩)
    · exact .inr ⟨fun ⟨ms, i3', mR, mC, hn, ⟨⟨hS1, hne⟩, hsub⟩, hlast⟩ => hno ⟨ms, i3', mR, mC, hn, hS1, hne, hsub, hlast⟩,
        i5, h5, hlt⟩
  rcases hsh with ⟨A1, B1, ea, KB, Y, rfl, rfl, he, hla, hpk, hA, -, hYn, -, hmac, hnc, -⟩ |
    ⟨A1, B1, ea, eb, Y, rfl, rfl, he, hla, hpk, hA, -, hYn, -, hmac, hnc, -⟩ |
    ⟨B1, A1, eb, KA, X, rfl, rfl, he, hlb, hpk, hA, -, hXn, -, hmac, -, hnc⟩ |
    ⟨B1, A1, eb, ea, X, rfl, rfl, he, hlb, hpk, hA, -, hXn, -, hmac, -, hnc⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := tuple5_inj hsid
    obtain ⟨eb, rfl, hlb⟩ := pk_honest (trP := trP) hinv hres hHB hpk
    exact concl_IN hbd hd h hlin hinv hres hHA he hla hlb hA hYn hmac hnc hK
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := tuple5_inj hsid
    obtain ⟨l, hl, hlb⟩ := pk_honest (trP := trP) hinv hres hHB hpk
    rw [hl] at hmac
    exact concl_ID hbd hd h hlin hinv hres hHA he hla hlb hA hYn hmac hnc hK
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := tuple5_inj hsid
    obtain ⟨ea, rfl, hla⟩ := pk_honest (trP := trP) hinv hres hHB hpk
    exact concl_RN hbd hd h hlin hinv he hlb hla hA hXn hmac hnc hK
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := tuple5_inj hsid
    obtain ⟨l, hl, hla⟩ := pk_honest (trP := trP) hinv hres hHB hpk
    rw [hl] at hmac hnc ⊢
    exact concl_RD hbd hd h hlin hinv hres he hlb hla hA hXn hmac hnc hK

end DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching

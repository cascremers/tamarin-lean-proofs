/-
  Setup for `SapicLkStatVerifProofs` (labels, invariants, the origin kit). Design document §14 item 31, §16 (D70, D152): the lemma `secrecy` of
  `examples/sapic/fast/statVerifLeftRight/stateverif_left_right.spthy` (StatVerif's security
  device, with the device's status in the store), on Tamarin's translation of the processes, proven
  with Bob DyLean's methodology, without hypotheses.

  A device has a key `sk` and a cell `<'F_status', s>`, set to `'init'` when it is created. Its first
  section (`lock s`, `Lock_0`) sets the cell to the requested `'left'` or `'right'` if it reads
  `'init'`; its second section (`Lock_1`) decrypts a pair `aenc(<x, y>, pk(sk))` and sends `x` if the
  cell reads `'left'`, `y` if it reads `'right'`. A user sends `aenc(<lm, rm>, pk(sk))` and logs
  `Exclusive(lm, rm)`; the lemma says that the attacker never knows both.

  * **Labels** (§16). The device key is secret, with the usage `devUsage sk`; its encryption predicate
    says that an honest encryption is a user's pair `<lm, rm>` (the user's state `State_111121111(lm,
    rm, s, sk)` was stored). `lm` is corrupt once some cell of `sk` (`Cell s sk`: `State_111(s, sk)` was
    stored) was set to `'left'` (`lmLab sk`), `rm` once one was set to `'right'` (`rmLab sk`).
  * **The restricted transition system** (`TamarinDyLean/ProtocolProofs/Restricted.lean`, D152), with `P` = `set_in` and
    `predicate_eq`: the second section's `if status = 'left'` knows that its lookup read the last
    `Insert(<'F_status', s>, 'left')`, so `lm`'s label is corrupt when the section sends `x = lm`.
  * **The locks** (`TamarinDyLean/ProtocolProofs/SapicLocks.lean`). `K(lm)` and `K(rm)` make both labels corrupt: the
    cell (one per key, by the origin lemmas) was set to `'left'` and to `'right'`, by two first sections
    (one insert per section: `ins_unique`), each of which read `'init'` under the lock. The later one's
    lookup reads the last insert before it, which is the earlier one's insert or a later one, never
    `'init'` (the creation of the cell comes before every lock on `s`), unless the two sections
    overlap, which `locking_0` excludes (`Locking.unlock_between`).
-/
import Distribution.examples.sapic.fast.statVerifLeftRight.stateverif_left_right.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Restricted
import TamarinDyLean.ProtocolProofs.SapicLocks

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace StatVerifSecurityDevice

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the encryption predicate -/

/-- `s` is the cell of the device key `k`: the step `new s` stored `State_111(s, k)`. -/
def Cell (s k : Bytes) (tr : ExecTrace) : Prop := Stored tr (Fact.State_111 s k)

/-- The cell `s` was set to `v`. -/
def SetTo (s v : Bytes) (tr : ExecTrace) : Prop :=
  ∃ i, ActionAt tr i (LAction.user (Action.Insert ⟪pub "F_status", s⟫ v))

theorem SetTo.later {s v : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : SetTo s v tr1) : SetTo s v tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

/-- **The label of a user's left message under the key `k`**: corrupt once a cell of `k` was set to
    `'left'`. -/
def lmLab (k : Bytes) : Label where
  IsCorrupt tr := ∃ s, SetTo s (pub "left") tr ∧ Cell s k tr
  isCorrupt_mono _ _ hle := fun ⟨s, h1, h2⟩ => ⟨s, h1.later hle, Stored.later hle h2⟩

/-- The label of a user's right message: corrupt once a cell of `k` was set to `'right'`. -/
def rmLab (k : Bytes) : Label where
  IsCorrupt tr := ∃ s, SetTo s (pub "right") tr ∧ Cell s k tr
  isCorrupt_mono _ _ hle := fun ⟨s, h1, h2⟩ => ⟨s, h1.later hle, Stored.later hle h2⟩

/-- The usage of the device key `k`. -/
def devUsage (k : Bytes) : Usage := { type := "StatVerifDeviceKey", tag := "", data := some k }

theorem devUsage_inj {a b : Bytes} (h : devUsage a = devUsage b) : a = b := by
  simp only [devUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- An honest encryption under the device key `k` is a user's pair. -/
instance preds : AppPreds where
  encPred u m tr := ∀ k, u = devUsage k → ∃ lm rm s, m = ⟪lm, rm⟫ ∧ Stored tr.erase (Fact.State_111121111 lm rm s k)
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h k hk
    obtain ⟨lm, rm, s, he, hs⟩ := h k hk
    exact ⟨lm, rm, s, he, Stored.later (Trace.erase.mono _ _ hle) hs⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The device key: secret, with its usage. -/
def skOk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage (devUsage k) tr

/-- A device's key and its cell. -/
def devOk (s k : Bytes) (tr : ProofTrace) : Prop := skOk k tr ∧ Cell s k tr.erase

def lmOk (k x : Bytes) (tr : ProofTrace) : Prop := x.Invariant tr ∧ x.label tr = lmLab k
def rmOk (k x : Bytes) (tr : ProofTrace) : Prop := x.Invariant tr ∧ x.label tr = rmLab k

/-- What the second section received under `pk(k)`: a publishable pair, or a user's pair. -/
def accOk (k x y : Bytes) (tr : ProofTrace) : Prop :=
  (x.Publishable tr ∧ y.Publishable tr) ∨ (lmOk k x tr ∧ rmOk k y tr)

/-- The second section looked up the cell `s` and read `st`. -/
def Looked (s st : Bytes) (tr : ExecTrace) : Prop :=
  ∃ i, ActionAt tr i (LAction.user (Action.IsIn ⟪pub "F_status", s⟫ st))

theorem inv_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Invariant tr1) : x.Invariant tr2 :=
  Bytes.Invariant.mono_fast _ _ _ hle h

theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 :=
  Bytes.Publishable.mono_fast _ _ _ hle h

theorem skOk_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : skOk k tr1) : skOk k tr2 :=
  lift3 hle h

theorem devOk_later {s k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : devOk s k tr1) : devOk s k tr2 :=
  ⟨skOk_later hle h.1, Stored.later (Trace.erase.mono _ _ hle) h.2⟩

theorem lmOk_later {k x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : lmOk k x tr1) : lmOk k x tr2 :=
  ⟨inv_later hle h.1, by rw [← Bytes.label.mono x tr1 tr2 hle (Bytes.wellFormed_of_invariant x tr1 h.1)]; exact h.2⟩

theorem rmOk_later {k x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : rmOk k x tr1) : rmOk k x tr2 :=
  ⟨inv_later hle h.1, by rw [← Bytes.label.mono x tr1 tr2 hle (Bytes.wellFormed_of_invariant x tr1 h.1)]; exact h.2⟩

theorem accOk_later {k x y : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : accOk k x y tr1) :
    accOk k x y tr2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨pub_later hle h1, pub_later hle h2⟩
  · exact .inr ⟨lmOk_later hle h1, rmOk_later hle h2⟩

theorem Looked.later {s st : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : Looked s st tr1) : Looked s st tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_11 k => skOk k tr
    | .State_111 _ k => skOk k tr
    | .State_1111 s k | .State_11111 s k | .State_111111 s k | .State_1111111 s k | .State_1111112 s k
    | .Semistate_11111121 s k | .State_11111121 s k | .State_111111212 s k | .Semistate_1111112121 s k
    | .State_1111112121 s k | .State_11112 s k | .Semistate_111121 s k | .State_111121 s k
    | .State_1111211 s k => devOk s k tr
    | .State_11111121211 _ s k => devOk s k tr
    | .State_111111212111 _ s k x y => devOk s k tr ∧ accOk k x y tr
    | .State_1111112121111 _ s k x y st | .State_11111121211112 _ s k x y st =>
        devOk s k tr ∧ accOk k x y tr ∧ Looked s st tr.erase
    | .State_11111121211111 _ s k x y _ | .State_111111212111111 _ s k x y _ =>
        devOk s k tr ∧ accOk k x y tr ∧ SetTo s (pub "left") tr.erase
    | .State_111111212111121 _ s k x y _ | .State_1111112121111211 _ s k x y _ =>
        devOk s k tr ∧ accOk k x y tr ∧ SetTo s (pub "right") tr.erase
    | .State_11112111 lm _ k => skOk k tr ∧ lmOk k lm tr
    | .State_111121111 lm rm _ k => skOk k tr ∧ lmOk k lm tr ∧ rmOk k rm tr
    | .State_1111211111 lm rm s k =>
        skOk k tr ∧ lmOk k lm tr ∧ rmOk k rm tr ∧ Stored tr.erase (Fact.State_111121111 lm rm s k)
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have hle' := Trace.erase.mono _ _ hle
    cases f
    all_goals first
      | trivial
      | exact skOk_later hle h
      | exact devOk_later hle h
      | exact ⟨devOk_later hle h.1, accOk_later hle h.2⟩
      | exact ⟨devOk_later hle h.1, accOk_later hle h.2.1, h.2.2.later hle'⟩
      | exact ⟨skOk_later hle h.1, lmOk_later hle h.2⟩
      | exact ⟨skOk_later hle h.1, lmOk_later hle h.2.1, rmOk_later hle h.2.2⟩
      | exact ⟨skOk_later hle h.1, lmOk_later hle h.2.1, rmOk_later hle h.2.2.1, Stored.later hle' h.2.2.2⟩

/-- `Exclusive(lm, rm)`: a user's pair, under some device key `k`. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Exclusive lm rm => ∃ k, lmOk k lm tr ∧ rmOk k rm tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

-- origin and uniqueness lemmas, and the stored premises of rule steps (D82)
#sapic_origin_kit

/-! ## Messages -/

theorem ea (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)

theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_node sig_known rfl a b

theorem pair_inj {a b c d : Bytes} : ⟪a, b⟫ = ⟪c, d⟫ ↔ a = c ∧ b = d := by
  constructor
  · intro h
    rw [hpair, hpair] at h
    have := (node_inj h).2
    simp only [List.cons.injEq, and_true] at this
    exact this
  · rintro ⟨rfl, rfl⟩; rfl

/-! ## The restricted transition system -/

/-- **The properties that the steps keep**: the restrictions `set_in` and `predicate_eq`. -/
def P (tr : ExecTrace) : Prop := set_in tr ∧ predicate_eq tr

theorem P_closed : PrefixClosed P := fun tr1 tr2 hle ⟨h1, h2⟩ =>
  ⟨SetIn.prefixClosed Action.Insert Action.IsIn tr1 tr2 hle h1, fun i a b hi => h2 i a b (actionAt_later hle hi)⟩

/-- A secret key with the usage `devUsage k` has that usage. -/
theorem skOk_usage {k : Bytes} {tr : ProofTrace} (hk : skOk k tr) : k.usage tr = devUsage k := by
  rcases hk.2.2 with hu | hu
  · exact hu
  · rw [hk.2.1] at hu; exact (secret_not_pub hu).elim

/-- A value whose label is corrupt is publishable. -/
theorem pub_of_corrupt {x : Bytes} {L : Label} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = L)
    (hc : L.IsCorrupt tr.erase) : x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun trL hleL _ => L.isCorrupt_mono _ _ hleL hc⟩

/-! ## The rules keep the invariant -/

abbrev L0 (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage :=
  fun _ _ => (fun _ => Label.pub, Usage.nothing)

abbrev LR (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)

end StatVerifSecurityDevice

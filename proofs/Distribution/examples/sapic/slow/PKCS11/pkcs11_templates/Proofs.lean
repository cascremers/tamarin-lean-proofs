/-
  Design document §14 item 31, §16 (D70, D152, D209): `cannot_obtain_key` of
  `examples/sapic/slow/PKCS11/pkcs11-templates.spthy` (the PKCS#11 model with attribute templates), on
  Tamarin's translation of the processes (123 rules), proven with Bob DyLean's methodology, without
  hypotheses.

  The device stores three templates (`<'F_template', name>`), and objects `<'obj', h>` with a key and
  its attributes `<k, atts>`. A key is created with attributes that some template permits (`Permits`,
  a restriction on the ten attributes), or imported by `unwrap` with the attributes of the wrapping
  key's unwrap template. The invariant:
  * **Templates.** Every stored template is one of the three (`trT`, `usT`, `untT`), and the
    attributes of every object are one of them (the ten restrictions of `Permits` make the attributes
    equal to the template's, `permits_inv`).
  * **Labels.** A key created with the attributes `atts` has the label `keyLab atts`: corrupt exactly
    when its attribute `sens` is not `'on'` (only `untT` keys, which `get_keyvalue` reveals), and the
    usage `keyUsage atts`.
  * **Encryptions.** An honest encryption under a trusted key (`trT`, which wraps and unwraps, but
    neither encrypts nor decrypts) has a usage key (`usT`) as its plaintext (`wrap` permits only
    keys of the wrapping template `usT`); one under a usage key has a plaintext of a logged
    `EncUsing` (`encrypt`), which is publishable. So `decrypt` (usage and untrusted keys) outputs
    only publishable values, and `unwrap` (trusted keys) imports only usage keys, with the template
    `usT`.
  The lookups use `set_in` and the checks their restrictions, in the transition system restricted to
  them (`TamarinDyLean/ProtocolProofs/Restricted.lean`, D152). The user projections `attdec(<…>) = dec`,
  `key(<k, t>) = k`, … are handled beside `KnownEqs` (`TamarinDyLean/ProtocolProofs/RenamedDest.lean`, D209).
-/
import Distribution.examples.sapic.slow.PKCS11.pkcs11_templates.Theory
import TamarinDyLean.ProtocolProofs.RenamedDest
import TamarinDyLean.ProtocolProofs.Restricted

open DY Tamarin
open Tamarin.Notation

namespace PKCS11TemplatePolicy

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Templates, labels, usages and the encryption predicate -/

/-- The template `trusted`: wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut. -/
def trT : Bytes := ⟪pub "on", pub "on", pub "off", pub "off", pub "on", pub "on", pub "on", pub "on", pub "usage",
  pub "usage"⟫
/-- The template `usage`. -/
def usT : Bytes := ⟪pub "off", pub "off", pub "on", pub "on", pub "on", pub "on", pub "off", pub "on", pub "undef",
  pub "undef"⟫
/-- The template `untrusted`. -/
def untT : Bytes := ⟪pub "off", pub "off", pub "on", pub "on", pub "off", pub "on", pub "off", pub "off", pub "undef",
  pub "undef"⟫

/-- One of the three templates. -/
def isTmpl (a : Bytes) : Prop := a = trT ∨ a = usT ∨ a = untT

/-- **The label of a key created with the attributes `a`**: corrupt when its attribute `sens` is not `'on'`. -/
def keyLab (a : Bytes) : Label := Label.ofProp (attsens(a) ≠ pub "on")

/-- The usage of a key created with the attributes `a`. -/
def keyUsage (a : Bytes) : Usage := { type := "PKCS11Key", tag := "", data := some a }

theorem keyUsage_inj {a b : Bytes} (h : keyUsage a = keyUsage b) : a = b := by
  simp only [keyUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- `EncUsing(k', m)` is logged for some `k'`. -/
def EncLogged (m : Bytes) (te : ExecTrace) : Prop := ∃ i k', ActionAt te i (LAction.user (Action.EncUsing k' m))

theorem EncLogged.later {m : Bytes} {t1 t2 : ExecTrace} (hle : t1 ≤ t2) (h : EncLogged m t1) : EncLogged m t2 :=
  let ⟨i, k', hi⟩ := h; ⟨i, k', actionAt_later hle hi⟩

/-- **Honest encryptions**: under a trusted key, of a usage key; under a usage key, of the plaintext
    of a logged `EncUsing`. -/
instance preds : AppPreds where
  encPred u m tr := (u = keyUsage trT → Bytes.label m tr = keyLab usT ∧ Bytes.usage m tr = keyUsage usT) ∧
    (u = keyUsage usT → EncLogged m tr.erase)
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 hwf hle h
    refine ⟨fun hu => ?_, fun hu => (h.2 hu).later (Trace.erase.mono _ _ hle)⟩
    obtain ⟨h1, h2⟩ := h.1 hu
    exact ⟨by rw [← Bytes.label.mono m tr1 tr2 hle hwf]; exact h1, by rw [← Bytes.usage.mono m tr1 tr2 hle hwf]; exact h2⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A key created with the attributes `a`. -/
def kInv (k a : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = keyLab a ∧ k.HasUsage (keyUsage a) tr

/-- An object `<k, a>` of the device. -/
def objOk (v : Bytes) (tr : ProofTrace) : Prop := ∃ k a, v = ⟪k, a⟫ ∧ isTmpl a ∧ kInv k a tr

/-- An object with a usage or untrusted key (which encrypts and decrypts). -/
def objUE (v : Bytes) (tr : ProofTrace) : Prop := ∃ k a, v = ⟪k, a⟫ ∧ (a = usT ∨ a = untT) ∧ kInv k a tr

/-- An object with the attributes `a`. -/
def objA (a v : Bytes) (tr : ProofTrace) : Prop := ∃ k, v = ⟪k, a⟫ ∧ kInv k a tr

/-- A ciphertext `senc(m, k)` that the attacker sent. -/
def encPub (m k : Bytes) (tr : ProofTrace) : Prop := (node "senc" [m, k]).Publishable tr

theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 :=
  Bytes.Publishable.mono_fast _ _ _ hle h

theorem kInv_later {k a : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : kInv k a tr1) : kInv k a tr2 :=
  lift3 hle h

theorem objOk_later {v : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : objOk v tr1) : objOk v tr2 :=
  let ⟨k, a, h1, h2, h3⟩ := h; ⟨k, a, h1, h2, kInv_later hle h3⟩

theorem objUE_later {v : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : objUE v tr1) : objUE v tr2 :=
  let ⟨k, a, h1, h2, h3⟩ := h; ⟨k, a, h1, h2, kInv_later hle h3⟩

theorem objA_later {a v : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : objA a v tr1) : objA a v tr2 :=
  let ⟨k, h1, h3⟩ := h; ⟨k, h1, kInv_later hle h3⟩

/-- The invariant of the creation process after the check of `Permits`. -/
def cInv (L_h k atts : Bytes) (tr : ProofTrace) : Prop := L_h.Publishable tr ∧ kInv k atts tr ∧ isTmpl atts

theorem cInv_later {L_h k atts : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : cInv L_h k atts tr1) :
    cInv L_h k atts tr2 :=
  ⟨pub_later hle h.1, kInv_later hle h.2.1, h.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    -- create
    | .State_1111111111111 _ lh _ _ => lh.Publishable tr
    | .State_11111111111111 _ lh atts k _ => lh.Publishable tr ∧ kInv k atts tr
    | .State_111111111111111 _ lh atts k _ templ => lh.Publishable tr ∧ kInv k atts tr ∧ isTmpl templ
    | .State_1111111111111111 _ lh atts k _ _ | .State_11111111111111111 _ lh atts k _ _
    | .State_111111111111111111 _ lh atts k _ _ | .State_1111111111111111111 _ lh atts k _ _
    | .State_11111111111111111111 _ lh atts k _ _ | .State_111111111111111111111 _ lh atts k _ _
    | .State_1111111111111111111111 _ lh atts k _ _ => cInv lh k atts tr
    -- decrypt
    | .State_11111111211 m _ k | .State_111111112111 _ m _ k => encPub m k tr
    | .State_1111111121111 _ m v _ k => encPub m k tr ∧ objOk v tr
    | .State_11111111211111 _ m v _ k => encPub m k tr ∧ objUE v tr
    | .State_111111112111111 _ m _ _ _ | .State_1111111121111111 _ m _ _ _ => m.Publishable tr
    -- encrypt
    | .State_1111111211 m _ | .State_11111112111 _ m _ => m.Publishable tr
    | .State_111111121111 _ m v _ => m.Publishable tr ∧ objOk v tr
    | .State_1111111211111 _ m v _ => m.Publishable tr ∧ objUE v tr
    | .State_11111112111111 _ m v _ => m.Publishable tr ∧ objUE v tr ∧ EncLogged m tr.erase
    -- wrap
    | .State_11111121111 _ _ v1 _ => objOk v1 tr
    | .State_111111211111 _ _ v1 v2 _ => objOk v1 tr ∧ objOk v2 tr
    | .State_1111112111111 _ _ v1 v2 _ => objA trT v1 tr ∧ objOk v2 tr
    | .State_11111121111111 _ _ v1 v2 wt _ => objA trT v1 tr ∧ objOk v2 tr ∧ wt = usT
    | .State_111111211111111 _ _ v1 v2 _ _ | .State_1111112111111111 _ _ v1 v2 _ _ =>
        objA trT v1 tr ∧ objA usT v2 tr
    -- unwrap
    | .State_11111211 _ k m _ | .State_111112111 _ k m _ _ => encPub m k tr
    | .State_1111121111 _ k m v _ _ => encPub m k tr ∧ objOk v tr
    | .State_11111211111 _ k m v _ _ => encPub m k tr ∧ objA trT v tr
    | .State_111112111111 _ _ m v _ _ => kInv m usT tr ∧ objA trT v tr
    | .State_1111121111111 ut _ _ m _ _ _ => kInv m usT tr ∧ ut = usT
    | .State_11111211111111 _ atts _ m _ _ _ => kInv m usT tr ∧ atts = usT
    | .State_111112111111111 _ atts h2 _ m _ _ _ => kInv m usT tr ∧ atts = usT ∧ h2.Publishable tr
    | .State_1111121111111111 _ _ h2 _ _ _ _ _ | .State_11111211111111111 _ _ h2 _ _ _ _ _
    | .State_111112111111111111 _ _ h2 _ _ _ _ _ | .State_1111121111111111111 _ _ h2 _ _ _ _ _
    | .State_11111211111111111111 _ _ h2 _ _ _ _ _ | .State_111112111111111111111 _ _ h2 _ _ _ _ _ =>
        h2.Publishable tr
    -- get_keyvalue
    | .State_111121111 v _ _ => objOk v tr
    | .State_1111211111 v _ _ | .State_11112111111 v _ _ => objA untT v tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Semistate_1111 => trivial
    | State_ => trivial
    | State_1 => trivial
    | State_11 => trivial
    | State_111 => trivial
    | State_1111 => trivial
    | State_11111 => trivial
    | State_111111 => trivial
    | State_1111111 => trivial
    | State_11111111 => trivial
    | State_111111111 => trivial
    | State_1111111111 => trivial
    | State_11111111111 _ _ => trivial
    | State_111111111111 _ _ _ => trivial
    | State_1111111111111 _ _ _ _ => exact pub_later hle h
    | State_11111111111111 _ _ _ _ _ => exact ⟨pub_later hle h.1, kInv_later hle h.2⟩
    | State_111111111111111 _ _ _ _ _ _ => exact ⟨pub_later hle h.1, kInv_later hle h.2.1, h.2.2⟩
    | State_1111111111111111 _ _ _ _ _ _ => exact cInv_later hle h
    | State_11111111111111111 _ _ _ _ _ _ => exact cInv_later hle h
    | State_111111111111111111 _ _ _ _ _ _ => exact cInv_later hle h
    | State_1111111111111111111 _ _ _ _ _ _ => exact cInv_later hle h
    | State_11111111111111111111 _ _ _ _ _ _ => exact cInv_later hle h
    | State_111111111111111111111 _ _ _ _ _ _ => exact cInv_later hle h
    | State_1111111111111111111111 _ _ _ _ _ _ => exact cInv_later hle h
    | State_11111111111111111111111 _ _ _ _ _ _ => trivial
    | State_111111111111111111111111 _ _ _ _ _ _ => trivial
    | State_1111111111111112 _ _ _ _ _ _ => trivial
    | State_111111111111112 _ _ _ _ _ => trivial
    | State_111111112 => trivial
    | State_1111111121 => trivial
    | State_11111111211 _ _ _ => exact pub_later hle h
    | State_111111112111 _ _ _ _ => exact pub_later hle h
    | State_1111111121111 _ _ _ _ _ => exact ⟨pub_later hle h.1, objOk_later hle h.2⟩
    | State_11111111211111 _ _ _ _ _ => exact ⟨pub_later hle h.1, objUE_later hle h.2⟩
    | State_111111112111111 _ _ _ _ _ => exact pub_later hle h
    | State_1111111121111111 _ _ _ _ _ => exact pub_later hle h
    | State_11111111211111111 _ _ _ _ _ => trivial
    | State_111111112111111111 _ _ _ _ _ => trivial
    | State_111111112111112 _ _ _ _ _ => trivial
    | State_11111111211112 _ _ _ _ _ => trivial
    | State_1111111121112 _ _ _ _ => trivial
    | State_11111112 => trivial
    | State_111111121 => trivial
    | State_1111111211 _ _ => exact pub_later hle h
    | State_11111112111 _ _ _ => exact pub_later hle h
    | State_111111121111 _ _ _ _ => exact ⟨pub_later hle h.1, objOk_later hle h.2⟩
    | State_1111111211111 _ _ _ _ => exact ⟨pub_later hle h.1, objUE_later hle h.2⟩
    | State_11111112111111 _ _ _ _ => exact ⟨pub_later hle h.1, objUE_later hle h.2.1, h.2.2.later (Trace.erase.mono _ _ hle)⟩
    | State_111111121111111 _ _ _ _ => trivial
    | State_1111111211111111 _ _ _ _ => trivial
    | State_1111111211112 _ _ _ _ => trivial
    | State_111111121112 _ _ _ => trivial
    | State_1111112 => trivial
    | State_11111121 => trivial
    | State_111111211 _ _ => trivial
    | State_1111112111 _ _ _ => trivial
    | State_11111121111 _ _ _ _ => exact objOk_later hle h
    | State_111111211111 _ _ _ _ _ => exact ⟨objOk_later hle h.1, objOk_later hle h.2⟩
    | State_1111112111111 _ _ _ _ _ => exact ⟨objA_later hle h.1, objOk_later hle h.2⟩
    | State_11111121111111 _ _ _ _ _ _ => exact ⟨objA_later hle h.1, objOk_later hle h.2.1, h.2.2⟩
    | State_111111211111111 _ _ _ _ _ _ => exact ⟨objA_later hle h.1, objA_later hle h.2⟩
    | State_1111112111111111 _ _ _ _ _ _ => exact ⟨objA_later hle h.1, objA_later hle h.2⟩
    | State_11111121111111111 _ _ _ _ _ _ => trivial
    | State_111111211111111111 _ _ _ _ _ _ => trivial
    | State_111111211111112 _ _ _ _ _ _ => trivial
    | State_11111121111112 _ _ _ _ _ => trivial
    | State_1111112111112 _ _ _ _ _ => trivial
    | State_111111211112 _ _ _ _ => trivial
    | State_11111121112 _ _ _ => trivial
    | State_111112 => trivial
    | State_1111121 => trivial
    | State_11111211 _ _ _ _ => exact pub_later hle h
    | State_111112111 _ _ _ _ _ => exact pub_later hle h
    | State_1111121111 _ _ _ _ _ _ => exact ⟨pub_later hle h.1, objOk_later hle h.2⟩
    | State_11111211111 _ _ _ _ _ _ => exact ⟨pub_later hle h.1, objA_later hle h.2⟩
    | State_111112111111 _ _ _ _ _ _ => exact ⟨kInv_later hle h.1, objA_later hle h.2⟩
    | State_1111121111111 _ _ _ _ _ _ _ => exact ⟨kInv_later hle h.1, h.2⟩
    | State_11111211111111 _ _ _ _ _ _ _ => exact ⟨kInv_later hle h.1, h.2⟩
    | State_111112111111111 _ _ _ _ _ _ _ _ => exact ⟨kInv_later hle h.1, h.2.1, pub_later hle h.2.2⟩
    | State_1111121111111111 _ _ _ _ _ _ _ _ => exact pub_later hle h
    | State_11111211111111111 _ _ _ _ _ _ _ _ => exact pub_later hle h
    | State_111112111111111111 _ _ _ _ _ _ _ _ => exact pub_later hle h
    | State_1111121111111111111 _ _ _ _ _ _ _ _ => exact pub_later hle h
    | State_11111211111111111111 _ _ _ _ _ _ _ _ => exact pub_later hle h
    | State_111112111111111111111 _ _ _ _ _ _ _ _ => exact pub_later hle h
    | State_1111121111111111111111 _ _ _ _ _ _ _ _ => trivial
    | State_11111211111111111111111 _ _ _ _ _ _ _ _ => trivial
    | State_11111211111112 _ _ _ _ _ _ _ => trivial
    | State_1111121111112 _ _ _ _ _ _ => trivial
    | State_111112111112 _ _ _ _ _ _ => trivial
    | State_11111211112 _ _ _ _ _ _ => trivial
    | State_1111121112 _ _ _ _ _ => trivial
    | State_11112 => trivial
    | State_111121 => trivial
    | State_1111211 _ => trivial
    | State_11112111 _ _ => trivial
    | State_111121111 _ _ _ => exact objOk_later hle h
    | State_1111211111 _ _ _ => exact objA_later hle h
    | State_11112111111 _ _ _ => exact objA_later hle h
    | State_111121111111 _ _ _ => trivial
    | State_1111211111111 _ _ _ => trivial
    | State_1111211112 _ _ _ => trivial
    | State_111121112 _ _ => trivial

/-- What an `Insert(x, v)` says: a template stored under its name; an object `<k, atts>`. -/
def insOk (x v : Bytes) (tr : ProofTrace) : Prop :=
  (∀ n, x = ⟪pub "F_template", n⟫ → (n = pub "trusted" ∧ v = trT) ∨ (n = pub "usage" ∧ v = usT) ∨
    (n = pub "untrusted" ∧ v = untT)) ∧
  (∀ h, x = ⟪pub "obj", h⟫ → objOk v tr)

/-- `NewKey(h, k, s)`: `k` has the label of attributes whose `sens` is `s`; `EncUsing(k, m)`: `m` is
    publishable. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .NewKey _ k s => k.Invariant tr ∧ ∃ a, k.label tr = keyLab a ∧ s = attsens(a)
    | .Insert x v => insOk x v tr
    | .EncUsing _ m => m.Publishable tr
    | _ => True

-- the trace invariant, and the attacker-knowledge theorem with the user projections (D209)
#tamarin_proof_invariant_dest

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_dest

/-! ## Messages -/

theorem sig_rules : sig.rules = [
    ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "attdec" [.app "pair" [.var 0, .app "pair" [.var 1, .app "pair" [.var 2, .app "pair" [.var 3, .app "pair" [.var 4, .app "pair" [.var 5, .app "pair" [.var 6, .app "pair" [.var 7, .app "pair" [.var 8, .var 9]]]]]]]]]], .var 3⟩,
    ⟨.app "attenc" [.app "pair" [.var 0, .app "pair" [.var 1, .app "pair" [.var 2, .app "pair" [.var 3, .app "pair" [.var 4, .app "pair" [.var 5, .app "pair" [.var 6, .app "pair" [.var 7, .app "pair" [.var 8, .var 9]]]]]]]]]], .var 2⟩,
    ⟨.app "attextr" [.app "pair" [.var 0, .app "pair" [.var 1, .app "pair" [.var 2, .app "pair" [.var 3, .app "pair" [.var 4, .app "pair" [.var 5, .app "pair" [.var 6, .app "pair" [.var 7, .app "pair" [.var 8, .var 9]]]]]]]]]], .var 5⟩,
    ⟨.app "attsens" [.app "pair" [.var 0, .app "pair" [.var 1, .app "pair" [.var 2, .app "pair" [.var 3, .app "pair" [.var 4, .app "pair" [.var 5, .app "pair" [.var 6, .app "pair" [.var 7, .app "pair" [.var 8, .var 9]]]]]]]]]], .var 4⟩,
    ⟨.app "atttrus" [.app "pair" [.var 0, .app "pair" [.var 1, .app "pair" [.var 2, .app "pair" [.var 3, .app "pair" [.var 4, .app "pair" [.var 5, .app "pair" [.var 6, .app "pair" [.var 7, .app "pair" [.var 8, .var 9]]]]]]]]]], .var 6⟩,
    ⟨.app "attunwrap" [.app "pair" [.var 0, .app "pair" [.var 1, .app "pair" [.var 2, .app "pair" [.var 3, .app "pair" [.var 4, .app "pair" [.var 5, .app "pair" [.var 6, .app "pair" [.var 7, .app "pair" [.var 8, .var 9]]]]]]]]]], .var 1⟩,
    ⟨.app "attut" [.app "pair" [.var 0, .app "pair" [.var 1, .app "pair" [.var 2, .app "pair" [.var 3, .app "pair" [.var 4, .app "pair" [.var 5, .app "pair" [.var 6, .app "pair" [.var 7, .app "pair" [.var 8, .var 9]]]]]]]]]], .var 9⟩,
    ⟨.app "attwrap" [.app "pair" [.var 0, .app "pair" [.var 1, .app "pair" [.var 2, .app "pair" [.var 3, .app "pair" [.var 4, .app "pair" [.var 5, .app "pair" [.var 6, .app "pair" [.var 7, .app "pair" [.var 8, .var 9]]]]]]]]]], .var 0⟩,
    ⟨.app "attwt" [.app "pair" [.var 0, .app "pair" [.var 1, .app "pair" [.var 2, .app "pair" [.var 3, .app "pair" [.var 4, .app "pair" [.var 5, .app "pair" [.var 6, .app "pair" [.var 7, .app "pair" [.var 8, .var 9]]]]]]]]]], .var 8⟩,
    ⟨.app "attwwt" [.app "pair" [.var 0, .app "pair" [.var 1, .app "pair" [.var 2, .app "pair" [.var 3, .app "pair" [.var 4, .app "pair" [.var 5, .app "pair" [.var 6, .app "pair" [.var 7, .app "pair" [.var 8, .var 9]]]]]]]]]], .var 7⟩,
    ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "key" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "sdec" [.app "senc" [.var 0, .var 1], .var 1], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "tem" [.app "pair" [.var 0, .var 1]], .var 1⟩] := rfl

theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_free _

theorem hsenc (m k : Bytes) : senc(m, k) = node "senc" [m, k] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem pair_inj {a b c d : Bytes} : ⟪a, b⟫ = ⟪c, d⟫ ↔ a = c ∧ b = d := by
  constructor
  · intro h
    rw [hpair, hpair] at h
    have := (node_inj h).2
    simp only [List.cons.injEq, and_true] at this
    exact this
  · rintro ⟨rfl, rfl⟩; rfl

/-- A 10-tuple as nested pairs. -/
theorem t10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) : ⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫ =
    node "pair" [x0, node "pair" [x1, node "pair" [x2, node "pair" [x3, node "pair" [x4, node "pair" [x5,
      node "pair" [x6, node "pair" [x7, node "pair" [x8, x9]]]]]]]]] := by
  simp only [tuple, pair_free]

set_option hygiene false in
/-- A projection of the theory's equations, on a 10-tuple or a pair. -/
local macro "app_proj" : tactic => `(tactic| (
  first | rw [t10] | rw [hpair]
  unfold Tamarin.app
  simp [sig_rules, Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, instEquationTerm, List.lookup, Semantics.Signature.dhSyms]))

theorem app_attwrap (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) :
    attwrap(⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫) = x0 := by app_proj

theorem app_attunwrap (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) :
    attunwrap(⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫) = x1 := by app_proj

theorem app_attenc (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) :
    attenc(⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫) = x2 := by app_proj

theorem app_attdec (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) :
    attdec(⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫) = x3 := by app_proj

theorem app_attsens (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) :
    attsens(⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫) = x4 := by app_proj

theorem app_attextr (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) :
    attextr(⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫) = x5 := by app_proj

theorem app_atttrus (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) :
    atttrus(⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫) = x6 := by app_proj

theorem app_attwwt (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) :
    attwwt(⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫) = x7 := by app_proj

theorem app_attwt (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) :
    attwt(⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫) = x8 := by app_proj

theorem app_attut (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bytes) :
    attut(⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫) = x9 := by app_proj

theorem app_key (k a : Bytes) : key(⟪k, a⟫) = k := by app_proj

theorem app_tem (k a : Bytes) : tem(⟪k, a⟫) = a := by app_proj

theorem app_sdec (m k : Bytes) : sdec(node "senc" [m, k], k) = m := by
  unfold Tamarin.app
  simp [sig_rules, Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, instEquationTerm, List.lookup, Semantics.Signature.dhSyms]

/-- `f(args)` is a node, or the result of an equation. -/
theorem app_cases (f : String) (args : List Bytes)
    (hms : (sig.multiset && f == "union" || sig.dh && Semantics.Signature.dhSyms.contains f) = false) :
    app sig f args = node f args ∨ ∃ r ∈ sig.rules, r.rewrite? f args = some (app sig f args) := by
  obtain ⟨hms, hdh⟩ := Bool.or_eq_false_iff.1 hms
  unfold Tamarin.app
  simp only [not_union hms, hdh, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => exact .inl rfl
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact .inr ⟨r, hr, hrw⟩

theorem pub_ne_node {c : String} {f : String} {args : List Bytes} : pub c ≠ node f args := by
  intro h
  have := bytes_disjoint.app_lit c.toUTF8
  rw [show (Literal.literalToBytes c.toUTF8 : Bytes) = pub c from rfl, h, view_node] at this
  cases this

/-- **`attwrap(a)` is a name only for a 10-tuple `a`.** -/
theorem attwrap_inv {a : Bytes} {c : String} (h : attwrap(a) = pub c) :
    ∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9, a = ⟪y0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟫ := by
  rcases app_cases "attwrap" [a] rfl with h' | ⟨r, hr, hrw⟩
  · rw [h'] at h; exact absurd h.symm pub_ne_node
  rw [sig_rules] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (have := rewrite_root rfl hrw; simp at this; done)
  obtain ⟨-, s, hs, -⟩ := rewrite_sound hrw
  simp only [instEquationTerms, instEquationTerm, List.cons.injEq, and_true] at hs
  exact ⟨_, _, _, _, _, _, _, _, _, _, by rw [hs, t10]⟩

theorem attwrap_trT : attwrap(trT) = pub "on" := by simp only [trT, app_attwrap]
theorem attunwrap_trT : attunwrap(trT) = pub "on" := by simp only [trT, app_attunwrap]
theorem attenc_trT : attenc(trT) = pub "off" := by simp only [trT, app_attenc]
theorem attdec_trT : attdec(trT) = pub "off" := by simp only [trT, app_attdec]
theorem attextr_trT : attextr(trT) = pub "on" := by simp only [trT, app_attextr]
theorem atttrus_trT : atttrus(trT) = pub "on" := by simp only [trT, app_atttrus]
theorem attwwt_trT : attwwt(trT) = pub "on" := by simp only [trT, app_attwwt]
theorem attwt_trT : attwt(trT) = pub "usage" := by simp only [trT, app_attwt]
theorem attut_trT : attut(trT) = pub "usage" := by simp only [trT, app_attut]
theorem attwrap_usT : attwrap(usT) = pub "off" := by simp only [usT, app_attwrap]
theorem attunwrap_usT : attunwrap(usT) = pub "off" := by simp only [usT, app_attunwrap]
theorem attenc_usT : attenc(usT) = pub "on" := by simp only [usT, app_attenc]
theorem attdec_usT : attdec(usT) = pub "on" := by simp only [usT, app_attdec]
theorem attextr_usT : attextr(usT) = pub "on" := by simp only [usT, app_attextr]
theorem atttrus_usT : atttrus(usT) = pub "off" := by simp only [usT, app_atttrus]
theorem attwwt_usT : attwwt(usT) = pub "on" := by simp only [usT, app_attwwt]
theorem attwt_usT : attwt(usT) = pub "undef" := by simp only [usT, app_attwt]
theorem attut_usT : attut(usT) = pub "undef" := by simp only [usT, app_attut]
theorem attwrap_untT : attwrap(untT) = pub "off" := by simp only [untT, app_attwrap]
theorem attunwrap_untT : attunwrap(untT) = pub "off" := by simp only [untT, app_attunwrap]
theorem attenc_untT : attenc(untT) = pub "on" := by simp only [untT, app_attenc]
theorem attdec_untT : attdec(untT) = pub "on" := by simp only [untT, app_attdec]
theorem attextr_untT : attextr(untT) = pub "on" := by simp only [untT, app_attextr]
theorem atttrus_untT : atttrus(untT) = pub "off" := by simp only [untT, app_atttrus]
theorem attwwt_untT : attwwt(untT) = pub "off" := by simp only [untT, app_attwwt]
theorem attwt_untT : attwt(untT) = pub "undef" := by simp only [untT, app_attwt]
theorem attut_untT : attut(untT) = pub "undef" := by simp only [untT, app_attut]

theorem tuple10_inj {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : Bytes}
    (h : ⟪x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟫ = ⟪y0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟫) :
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 ∧ x6 = y6 ∧ x7 = y7 ∧ x8 = y8 ∧ x9 = y9 := by
  have := Tamarin.tuple_inj_of_free pair_free (by simp) h
  simpa using this

/-- **`Permits`**: attributes with the ten attributes of a template are the template. -/
theorem permits_inv {T a : Bytes} (hT : isTmpl T)
    (h0 : attwrap(T) = attwrap(a)) (h1 : attunwrap(T) = attunwrap(a)) (h2 : attenc(T) = attenc(a))
    (h3 : attdec(T) = attdec(a)) (h4 : attsens(T) = attsens(a)) (h5 : attextr(T) = attextr(a))
    (h6 : atttrus(T) = atttrus(a)) (h7 : attwwt(T) = attwwt(a)) (h8 : attwt(T) = attwt(a))
    (h9 : attut(T) = attut(a)) : a = T := by
  have hw : ∃ c, attwrap(T) = pub c := by
    rcases hT with rfl | rfl | rfl
    · exact ⟨_, attwrap_trT⟩
    · exact ⟨_, attwrap_usT⟩
    · exact ⟨_, attwrap_untT⟩
  obtain ⟨c, hc⟩ := hw
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, rfl⟩ := attwrap_inv (h0 ▸ hc)
  simp only [app_attwrap, app_attunwrap, app_attenc, app_attdec, app_attsens, app_attextr, app_atttrus,
    app_attwwt, app_attwt, app_attut] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases hT with rfl | rfl | rfl <;>
  · simp only [trT, usT, untT, app_attwrap, app_attunwrap, app_attenc, app_attdec, app_attsens, app_attextr,
      app_atttrus, app_attwwt, app_attwt, app_attut] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
    rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9]

theorem tmpl_ne_tr_us : usT ≠ trT := by
  intro h; have := (tuple10_inj h).1; exact absurd this (pub_ne (by decide))
theorem tmpl_ne_tr_unt : untT ≠ trT := by
  intro h; have := (tuple10_inj h).1; exact absurd this (pub_ne (by decide))

/-- The attribute `sens` of the templates. -/
theorem sens_tr : attsens(trT) = pub "on" := by simp only [trT, app_attsens]
theorem sens_us : attsens(usT) = pub "on" := by simp only [usT, app_attsens]
theorem sens_unt : attsens(untT) = pub "off" := by simp only [untT, app_attsens]

/-- A key of a template with `sens` `'on'` is not corrupt. -/
theorem keyLab_not {a : Bytes} (ha : attsens(a) = pub "on") {te : ExecTrace} : ¬ (keyLab a).IsCorrupt te :=
  fun h => h ha

/-- A value with the public label is publishable. -/
theorem pub_of_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩

/-- A key of the template `untT` is publishable. -/
theorem kInv_unt_pub {k : Bytes} {tr : ProofTrace} (h : kInv k untT tr) : k.Publishable tr :=
  ⟨h.1, by
    rw [h.2.1]
    exact fun _ _ _ => show attsens(untT) ≠ pub "on" by rw [sens_unt]; exact pub_ne (by decide)⟩

/-- A key of a template with `sens` `'on'` has its usage. -/
theorem kInv_usage {k a : Bytes} {tr : ProofTrace} (ha : attsens(a) = pub "on") (h : kInv k a tr) :
    k.usage tr = keyUsage a := by
  rcases h.2.2 with hu | hu
  · exact hu
  · rw [h.2.1] at hu
    exact absurd (hu tr.erase (Trace.le_refl _) (Label.isCorrupt_pub _)) (fun h' => h' ha)

/-- A key of a template with `sens` `'on'` is not publishable. -/
theorem kInv_not_pub {k a : Bytes} {tr : ProofTrace} (ha : attsens(a) = pub "on") (h : kInv k a tr)
    (hp : k.Publishable tr) : False := by
  have := hp.2 tr.erase (Trace.le_refl _) (Label.isCorrupt_pub _)
  rw [h.2.1] at this
  exact this ha

/-! ## The restricted transition system -/

/-- **The properties that the steps keep**: `set_in`, `predicate_eq` and the restrictions of the checks. -/
def P (tr : ExecTrace) : Prop :=
  set_in tr ∧ predicate_eq tr ∧ Restr_ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_111111111111111_1 tr ∧ Restr_ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111111121111_1 tr ∧ Restr_ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111121111_1 tr ∧ Restr_ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111211111_1 tr ∧ Restr_ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_11111121111111_1 tr ∧ Restr_ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111121111_1 tr ∧ Restr_ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_1111121111111_1 tr ∧ Restr_ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111121111_1 tr

theorem P_closed : PrefixClosed P := fun tr1 tr2 hle ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
  ⟨SetIn.prefixClosed Action.Insert Action.IsIn tr1 tr2 hle h1,
   fun i a b hi => h2 i a b (actionAt_later hle hi),
   fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 hi => h3 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 (actionAt_later hle hi),
   fun a0 a1 hi => h4 a0 a1 (actionAt_later hle hi),
   fun a0 a1 hi => h5 a0 a1 (actionAt_later hle hi),
   fun a0 a1 a2 a3 a4 a5 hi => h6 a0 a1 a2 a3 a4 a5 (actionAt_later hle hi),
   fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 hi => h7 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 (actionAt_later hle hi),
   fun a0 a1 hi => h8 a0 a1 (actionAt_later hle hi),
   fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 hi => h9 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 (actionAt_later hle hi),
   fun a0 a1 hi => h10 a0 a1 (actionAt_later hle hi)⟩

/-! ## What the restrictions give -/

/-- The invariant of an `Insert` logged at `i`. -/
theorem ins_inv {trP : ProofTrace} (hinv : trP.Invariant) {i : Nat} {x v : Bytes}
    (h : ActionAt trP.erase i (LAction.user (Action.Insert x v))) : insOk x v (trP.prefix i) := by
  obtain ⟨ri, -, -, hi⟩ := act_inv hinv h
  exact hi

/-- **A lookup of an object** (`set_in`): it was inserted. -/
theorem lookup_obj {trP : ProofTrace} (hinv : trP.Invariant) (hP : P trP.erase) {t : Nat} {h v : Bytes}
    (hact : ActionAt trP.erase t (LAction.user (Action.IsIn ⟪pub "obj", h⟫ v))) : objOk v trP := by
  obtain ⟨t2, ⟨h2, -⟩, -⟩ := hP.1 _ _ t hact
  exact objOk_later (Trace.prefix_le trP t2) ((ins_inv hinv h2).2 h rfl)

/-- **A lookup of a template** (`set_in`): one of the three, by its name. -/
theorem lookup_tmpl {trP : ProofTrace} (hinv : trP.Invariant) (hP : P trP.erase) {t : Nat} {n v : Bytes}
    (hact : ActionAt trP.erase t (LAction.user (Action.IsIn ⟪pub "F_template", n⟫ v))) :
    (n = pub "trusted" ∧ v = trT) ∨ (n = pub "usage" ∧ v = usT) ∨ (n = pub "untrusted" ∧ v = untT) := by
  obtain ⟨t2, ⟨h2, -⟩, -⟩ := hP.1 _ _ t hact
  exact (ins_inv hinv h2).1 n rfl

theorem isTmpl_of_lookup {n v : Bytes}
    (h : (n = pub "trusted" ∧ v = trT) ∨ (n = pub "usage" ∧ v = usT) ∨ (n = pub "untrusted" ∧ v = untT)) :
    isTmpl v := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- The lookup of the template named `'usage'` gives `usT`. -/
theorem usage_of_lookup {v : Bytes}
    (h : (pub "usage" = pub "trusted" ∧ v = trT) ∨ (pub "usage" = pub "usage" ∧ v = usT) ∨
      (pub "usage" = pub "untrusted" ∧ v = untT)) : v = usT := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (pub_ne (by decide))
  · exact h
  · exact absurd h (pub_ne (by decide))

/-- A received `senc(m, k)` under a key `k` of a template with `sens` `'on'` is an honest encryption. -/
theorem encPub_honest {m k a : Bytes} {tr : ProofTrace} (ha : attsens(a) = pub "on") (hk : kInv k a tr)
    (h : encPub m k tr) :
    m.Invariant tr ∧ (Bytes.label m tr).CanFlow (Bytes.label k tr) tr.erase ∧ AppPreds.encPred (keyUsage a) m tr := by
  obtain ⟨hm, he | ⟨-, hkp⟩⟩ := senc_inv h
  · obtain ⟨hf, hp⟩ := he
    refine ⟨hm, hf, ?_⟩
    have hu := kInv_usage ha hk
    rw [hu] at hp
    exact hp
  · exact (kInv_not_pub ha hk hkp).elim

/-- A received `senc(m, k)` under a publishable key: `m` is publishable. -/
theorem encPub_pubkey {m k : Bytes} {tr : ProofTrace} (hk : k.Publishable tr) (h : encPub m k tr) :
    m.Publishable tr := by
  obtain ⟨hm, ⟨hf, -⟩ | ⟨hmp, -⟩⟩ := senc_inv h
  · exact ⟨hm, Label.canFlow_trans _ _ _ _ hf hk.2⟩
  · exact hmp

/-! ## The rules keep the invariant -/

abbrev L0 (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage :=
  fun _ _ => (fun _ => Label.pub, Usage.nothing)

abbrev LR (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)

set_option hygiene false in
/-- A rule that passes its state on: premise 0's invariant gives each conclusion's (or the
    conclusion's is trivial), and the rule has no actions with invariants and no outputs. -/
local macro "sapic_pass " r:ident : tactic => `(tactic| (
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [$r:ident]⟩⟩
  rule_concs $r
  all_goals first | trivial | exact FactInv.inv_later _ _ _ hle h))

theorem r0_ok : RuleInv Init (L0 _) := ⟨by rule_triv Init⟩
theorem r4_ok : RuleInv p_0_111 (L0 _) := ⟨by rule_triv p_0_111⟩
theorem r5_ok : RuleInv p_1_111 (L0 _) := ⟨by rule_triv p_1_111⟩
theorem r6_ok : RuleInv p_0_1111 (L0 _) := ⟨by rule_triv p_0_1111⟩
theorem r7_ok : RuleInv p_0_11111 (L0 _) := ⟨by rule_triv p_0_11111⟩
theorem r8_ok : RuleInv p_0_111111 (L0 _) := ⟨by rule_triv p_0_111111⟩
theorem r9_ok : RuleInv p_0_1111111 (L0 _) := ⟨by rule_triv p_0_1111111⟩
theorem r10_ok : RuleInv p_0_11111111 (L0 _) := ⟨by rule_triv p_0_11111111⟩
theorem r11_ok : RuleInv create_0_111111111 (L0 _) := ⟨by rule_triv create_0_111111111⟩
theorem r12_ok : RuleInv increateattsptr_0_1111111111 (L0 _) := ⟨by rule_triv increateattsptr_0_1111111111⟩
theorem r13_ok : RuleInv lockdevice_0_11111111111 (L0 _) := ⟨by rule_triv lockdevice_0_11111111111⟩
theorem r17_ok : RuleInv lookupFtemplateptrastempl_1_11111111111111 (L0 _) := ⟨by rule_triv lookupFtemplateptrastempl_1_11111111111111⟩
theorem r19_ok : RuleInv ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_111111111111111 (L0 _) := ⟨by rule_triv ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_111111111111111⟩
theorem r27_ok : RuleInv unlockdevice_0_11111111111111111111111 (L0 _) := ⟨by rule_triv unlockdevice_0_11111111111111111111111⟩
theorem r28_ok : RuleInv p_0_111111111111111111111111 (L0 _) := ⟨by rule_triv p_0_111111111111111111111111⟩
theorem r29_ok : RuleInv p_0_1111111111111112 (L0 _) := ⟨by rule_triv p_0_1111111111111112⟩
theorem r30_ok : RuleInv p_0_111111111111112 (L0 _) := ⟨by rule_triv p_0_111111111111112⟩
theorem r31_ok : RuleInv decrypt_0_111111112 (L0 _) := ⟨by rule_triv decrypt_0_111111112⟩
theorem r35_ok : RuleInv lookupobjLhasv_1_111111112111 (L0 _) := ⟨by rule_triv lookupobjLhasv_1_111111112111⟩
theorem r37_ok : RuleInv ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111111121111 (L0 _) := ⟨by rule_triv ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111111121111⟩
theorem r39_ok : RuleInv ifkeyvk_1_11111111211111 (L0 _) := ⟨by rule_triv ifkeyvk_1_11111111211111⟩
theorem r42_ok : RuleInv unlockdevice_0_11111111211111111 (L0 _) := ⟨by rule_triv unlockdevice_0_11111111211111111⟩
theorem r43_ok : RuleInv p_0_111111112111111111 (L0 _) := ⟨by rule_triv p_0_111111112111111111⟩
theorem r44_ok : RuleInv p_0_111111112111112 (L0 _) := ⟨by rule_triv p_0_111111112111112⟩
theorem r45_ok : RuleInv p_0_11111111211112 (L0 _) := ⟨by rule_triv p_0_11111111211112⟩
theorem r46_ok : RuleInv p_0_1111111121112 (L0 _) := ⟨by rule_triv p_0_1111111121112⟩
theorem r47_ok : RuleInv encrypt_0_11111112 (L0 _) := ⟨by rule_triv encrypt_0_11111112⟩
theorem r51_ok : RuleInv lookupobjLhasv_1_11111112111 (L0 _) := ⟨by rule_triv lookupobjLhasv_1_11111112111⟩
theorem r53_ok : RuleInv ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111121111 (L0 _) := ⟨by rule_triv ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111121111⟩
theorem r56_ok : RuleInv unlockdevice_0_111111121111111 (L0 _) := ⟨by rule_triv unlockdevice_0_111111121111111⟩
theorem r57_ok : RuleInv p_0_1111111211111111 (L0 _) := ⟨by rule_triv p_0_1111111211111111⟩
theorem r58_ok : RuleInv p_0_1111111211112 (L0 _) := ⟨by rule_triv p_0_1111111211112⟩
theorem r59_ok : RuleInv p_0_111111121112 (L0 _) := ⟨by rule_triv p_0_111111121112⟩
theorem r60_ok : RuleInv wrap_0_1111112 (L0 _) := ⟨by rule_triv wrap_0_1111112⟩
theorem r61_ok : RuleInv inhh_0_11111121 (L0 _) := ⟨by rule_triv inhh_0_11111121⟩
theorem r62_ok : RuleInv lockdevice_0_111111211 (L0 _) := ⟨by rule_triv lockdevice_0_111111211⟩
theorem r64_ok : RuleInv lookupobjhasv_1_1111112111 (L0 _) := ⟨by rule_triv lookupobjhasv_1_1111112111⟩
theorem r66_ok : RuleInv lookupobjhasv_1_11111121111 (L0 _) := ⟨by rule_triv lookupobjhasv_1_11111121111⟩
theorem r68_ok : RuleInv ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111211111 (L0 _) := ⟨by rule_triv ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111211111⟩
theorem r70_ok : RuleInv lookupFtemplateattwttemvaswt_1_1111112111111 (L0 _) := ⟨by rule_triv lookupFtemplateattwttemvaswt_1_1111112111111⟩
theorem r72_ok : RuleInv ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_11111121111111 (L0 _) := ⟨by rule_triv ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_11111121111111⟩
theorem r75_ok : RuleInv unlockdevice_0_11111121111111111 (L0 _) := ⟨by rule_triv unlockdevice_0_11111121111111111⟩
theorem r76_ok : RuleInv p_0_111111211111111111 (L0 _) := ⟨by rule_triv p_0_111111211111111111⟩
theorem r77_ok : RuleInv p_0_111111211111112 (L0 _) := ⟨by rule_triv p_0_111111211111112⟩
theorem r78_ok : RuleInv p_0_11111121111112 (L0 _) := ⟨by rule_triv p_0_11111121111112⟩
theorem r79_ok : RuleInv p_0_1111112111112 (L0 _) := ⟨by rule_triv p_0_1111112111112⟩
theorem r80_ok : RuleInv p_0_111111211112 (L0 _) := ⟨by rule_triv p_0_111111211112⟩
theorem r81_ok : RuleInv p_0_11111121112 (L0 _) := ⟨by rule_triv p_0_11111121112⟩
theorem r82_ok : RuleInv unwrap_0_111112 (L0 _) := ⟨by rule_triv unwrap_0_111112⟩
theorem r86_ok : RuleInv lookupobjLhasv_1_111112111 (L0 _) := ⟨by rule_triv lookupobjLhasv_1_111112111⟩
theorem r88_ok : RuleInv ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111121111 (L0 _) := ⟨by rule_triv ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111121111⟩
theorem r90_ok : RuleInv ifkeyvk_1_11111211111 (L0 _) := ⟨by rule_triv ifkeyvk_1_11111211111⟩
theorem r92_ok : RuleInv lookupFtemplateattuttemvasut_1_111112111111 (L0 _) := ⟨by rule_triv lookupFtemplateattuttemvasut_1_111112111111⟩
theorem r94_ok : RuleInv ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_1111121111111 (L0 _) := ⟨by rule_triv ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_1111121111111⟩
theorem r103_ok : RuleInv unlockdevice_0_1111121111111111111111 (L0 _) := ⟨by rule_triv unlockdevice_0_1111121111111111111111⟩
theorem r104_ok : RuleInv p_0_11111211111111111111111 (L0 _) := ⟨by rule_triv p_0_11111211111111111111111⟩
theorem r105_ok : RuleInv p_0_11111211111112 (L0 _) := ⟨by rule_triv p_0_11111211111112⟩
theorem r106_ok : RuleInv p_0_1111121111112 (L0 _) := ⟨by rule_triv p_0_1111121111112⟩
theorem r107_ok : RuleInv p_0_111112111112 (L0 _) := ⟨by rule_triv p_0_111112111112⟩
theorem r108_ok : RuleInv p_0_11111211112 (L0 _) := ⟨by rule_triv p_0_11111211112⟩
theorem r109_ok : RuleInv p_0_1111121112 (L0 _) := ⟨by rule_triv p_0_1111121112⟩
theorem r110_ok : RuleInv getkeyvalue_0_11112 (L0 _) := ⟨by rule_triv getkeyvalue_0_11112⟩
theorem r111_ok : RuleInv inLh_0_111121 (L0 _) := ⟨by rule_triv inLh_0_111121⟩
theorem r112_ok : RuleInv lockdevice_0_1111211 (L0 _) := ⟨by rule_triv lockdevice_0_1111211⟩
theorem r114_ok : RuleInv lookupobjLhasv_1_11112111 (L0 _) := ⟨by rule_triv lookupobjLhasv_1_11112111⟩
theorem r116_ok : RuleInv ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111121111 (L0 _) := ⟨by rule_triv ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111121111⟩
theorem r119_ok : RuleInv unlockdevice_0_111121111111 (L0 _) := ⟨by rule_triv unlockdevice_0_111121111111⟩
theorem r120_ok : RuleInv p_0_1111211111111 (L0 _) := ⟨by rule_triv p_0_1111211111111⟩
theorem r121_ok : RuleInv p_0_1111211112 (L0 _) := ⟨by rule_triv p_0_1111211112⟩
theorem r122_ok : RuleInv p_0_111121112 (L0 _) := ⟨by rule_triv p_0_111121112⟩
theorem r22_ok : RuleInv eventWrapKeyLhkattwrapatts_0_111111111111111111 (L0 _) := ⟨by sapic_pass eventWrapKeyLhkattwrapatts_0_111111111111111111⟩
theorem r23_ok : RuleInv eventDecKeyLhkattdecatts_0_1111111111111111111 (L0 _) := ⟨by sapic_pass eventDecKeyLhkattdecatts_0_1111111111111111111⟩
theorem r24_ok : RuleInv eventEncKeyLhkattencatts_0_11111111111111111111 (L0 _) := ⟨by sapic_pass eventEncKeyLhkattencatts_0_11111111111111111111⟩
theorem r25_ok : RuleInv eventUnwrapKeyLhkattunwrapatts_0_111111111111111111111 (L0 _) := ⟨by sapic_pass eventUnwrapKeyLhkattunwrapatts_0_111111111111111111111⟩
theorem r33_ok : RuleInv lockdevice_0_11111111211 (L0 _) := ⟨by sapic_pass lockdevice_0_11111111211⟩
theorem r40_ok : RuleInv eventDecUsingkm_0_111111112111111 (L0 _) := ⟨by sapic_pass eventDecUsingkm_0_111111112111111⟩
theorem r49_ok : RuleInv lockdevice_0_1111111211 (L0 _) := ⟨by sapic_pass lockdevice_0_1111111211⟩
theorem r73_ok : RuleInv eventWrapkeyvkeyv_0_111111211111111 (L0 _) := ⟨by sapic_pass eventWrapkeyvkeyv_0_111111211111111⟩
theorem r84_ok : RuleInv lockdevice_0_11111211 (L0 _) := ⟨by sapic_pass lockdevice_0_11111211⟩
theorem r97_ok : RuleInv eventUnwrappedhmatts_0_1111121111111111 (L0 _) := ⟨by sapic_pass eventUnwrappedhmatts_0_1111121111111111⟩
theorem r98_ok : RuleInv eventWrapKeyhmattwrapatts_0_11111211111111111 (L0 _) := ⟨by sapic_pass eventWrapKeyhmattwrapatts_0_11111211111111111⟩
theorem r99_ok : RuleInv eventDecKeyhmattdecatts_0_111112111111111111 (L0 _) := ⟨by sapic_pass eventDecKeyhmattdecatts_0_111112111111111111⟩
theorem r100_ok : RuleInv eventEncKeyhmattencatts_0_1111121111111111111 (L0 _) := ⟨by sapic_pass eventEncKeyhmattencatts_0_1111121111111111111⟩
theorem r101_ok : RuleInv eventUnwrapKeyhmattunwrapatts_0_11111211111111111111 (L0 _) := ⟨by sapic_pass eventUnwrapKeyhmattunwrapatts_0_11111211111111111111⟩
theorem r117_ok : RuleInv eventGetKeyValuekeyv_0_1111211111 (L0 _) := ⟨by sapic_pass eventGetKeyValuekeyv_0_1111211111⟩
/-! ### The templates (`Init`) -/

theorem r1_ok : RuleInv insertFtemplatetrustedononoffoffononononusageusage_0_ (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ => ⟨?_, by simp [insertFtemplatetrustedononoffoffononononusageusage_0_]⟩⟩
  · simp only [insertFtemplatetrustedononoffoffononononusageusage_0_, List.mem_singleton] at ha
    subst ha
    exact ⟨fun n hn => .inl ⟨((pair_inj.1 hn).2).symm, rfl⟩, fun h hh => absurd (pair_inj.1 hh).1 (pub_ne (by decide))⟩
  · rule_concs insertFtemplatetrustedononoffoffononononusageusage_0_
    all_goals trivial⟩

theorem r2_ok : RuleInv insertFtemplateusageoffoffononononoffonundefundef_0_1 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ => ⟨?_, by simp [insertFtemplateusageoffoffononononoffonundefundef_0_1]⟩⟩
  · simp only [insertFtemplateusageoffoffononononoffonundefundef_0_1, List.mem_singleton] at ha
    subst ha
    exact ⟨fun n hn => .inr (.inl ⟨((pair_inj.1 hn).2).symm, rfl⟩), fun h hh => absurd (pair_inj.1 hh).1 (pub_ne (by decide))⟩
  · rule_concs insertFtemplateusageoffoffononononoffonundefundef_0_1
    all_goals trivial⟩

theorem r3_ok : RuleInv insertFtemplateuntrustedoffoffononoffonoffoffundefundef_0_11 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ => ⟨?_, by simp [insertFtemplateuntrustedoffoffononoffonoffoffundefundef_0_11]⟩⟩
  · simp only [insertFtemplateuntrustedoffoffononoffonoffoffundefundef_0_11, List.mem_singleton] at ha
    subst ha
    exact ⟨fun n hn => .inr (.inr ⟨((pair_inj.1 hn).2).symm, rfl⟩), fun h hh => absurd (pair_inj.1 hh).1 (pub_ne (by decide))⟩
  · rule_concs insertFtemplateuntrustedoffoffononoffonoffoffundefundef_0_11
    all_goals trivial⟩

/-! ### Creating a key -/

/-- `new L_h`: a public handle. -/
theorem r14_ok : RuleInv newLh_0_111111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newLh_0_111111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newLh_0_111111111111]⟩⟩
  rule_concs newLh_0_111111111111
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact pub_of_label hi hl⟩

/-- `new k`: the label and usage of the attributes `atts`. -/
theorem r15_ok : RuleInv newk_0_1111111111111 (fun σ _ => (fun _ => keyLab σ.«atts.1», keyUsage σ.«atts.1»)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 : σ.«L_h.1».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newk_0_1111111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newk_0_1111111111111]⟩⟩
  rule_concs newk_0_1111111111111
  exact ⟨pub_later hle h1, lift3 hle (hfr 0 (by decide))⟩⟩

/-- `lookup <'F_template', ptr> as templ` (`set_in`): a template. -/
theorem r16_ok : RuleInvR P lookupFtemplateptrastempl_0_11111111111111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : σ.«L_h.1».Publishable tr ∧ kInv σ.«k.1» σ.«atts.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupFtemplateptrastempl_0_11111111111111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupFtemplateptrastempl_0_11111111111111]⟩⟩
  rule_concs lookupFtemplateptrastempl_0_11111111111111
  exact ⟨pub_later hle h1.1, kInv_later hle h1.2,
    isTmpl_of_lookup (lookup_tmpl hinv' hP (actionAt_of_loggedAt hlog (List.mem_cons_self ..)))⟩⟩

/-- `if Permits(templ, atts)` (its restriction): `atts` is the template. -/
theorem r18_ok : RuleInvR P ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_111111111111111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : σ.«L_h.1».Publishable tr ∧ kInv σ.«k.1» σ.«atts.1» tr ∧ isTmpl σ.«templ.1» :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_111111111111111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_111111111111111]⟩⟩
  rule_concs ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_111111111111111
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩ :=
    hP.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  have ha := permits_inv h1.2.2 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  exact ⟨pub_later hle h1.1, kInv_later hle h1.2.1, ha ▸ h1.2.2⟩⟩

/-- `event NewKey(L_h, k, attsens(atts))`. -/
theorem r20_ok : RuleInv eventNewKeyLhkattsensatts_0_1111111111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : cInv σ.«L_h.1» σ.«k.1» σ.«atts.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ => ⟨?_, by simp [eventNewKeyLhkattsensatts_0_1111111111111111]⟩⟩
  · simp only [eventNewKeyLhkattsensatts_0_1111111111111111, List.mem_singleton] at ha
    subst ha
    exact ⟨h1.2.1.1, σ.«atts.1», h1.2.1.2.1, rfl⟩
  · rule_concs eventNewKeyLhkattsensatts_0_1111111111111111
    exact cInv_later hle h1⟩

/-- `insert <'obj', L_h>, <k, atts>`. -/
theorem r21_ok : RuleInv insertobjLhkatts_0_11111111111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : cInv σ.«L_h.1» σ.«k.1» σ.«atts.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ => ⟨?_, by simp [insertobjLhkatts_0_11111111111111111]⟩⟩
  · simp only [insertobjLhkatts_0_11111111111111111, List.mem_singleton] at ha
    subst ha
    exact ⟨fun n hn => absurd (pair_inj.1 hn).1 (pub_ne (by decide)),
      fun _ _ => ⟨σ.«k.1», σ.«atts.1», rfl, h1.2.2, h1.2.1⟩⟩
  · rule_concs insertobjLhkatts_0_11111111111111111
    exact cInv_later hle h1⟩

/-- `out(L_h)`. -/
theorem r26_ok : RuleInv outLh_0_1111111111111111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : cInv σ.«L_h.1» σ.«k.1» σ.«atts.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outLh_0_1111111111111111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outLh_0_1111111111111111111111
    all_goals trivial
  · intro o ho
    simp only [outLh_0_1111111111111111111111, List.mem_singleton] at ho
    subst ho
    exact pub_later hle h1.1⟩

/-! ### Decryption -/

theorem r32_ok : RuleInv inLhsencmk_0_1111111121 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.«L_h.2», senc(σ.«m.1», σ.«k.2»)⟫)) (by simp [inLhsencmk_0_1111111121])
  simp only [Prem.fact, stateInv_In] at h2
  refine ⟨by simp [eventInv_mkInstance, inLhsencmk_0_1111111121, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inLhsencmk_0_1111111121]⟩⟩
  rule_concs inLhsencmk_0_1111111121
  have h3 := tuple_args_pub h2 (by simp) (senc(σ.«m.1», σ.«k.2»)) (by simp)
  rw [hsenc] at h3
  exact pub_later hle h3⟩

theorem r34_ok : RuleInvR P lookupobjLhasv_0_111111112111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : encPub σ.«m.1» σ.«k.2» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupobjLhasv_0_111111112111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupobjLhasv_0_111111112111]⟩⟩
  rule_concs lookupobjLhasv_0_111111112111
  exact ⟨pub_later hle h1, lookup_obj hinv' hP (actionAt_of_loggedAt hlog (List.mem_cons_self ..))⟩⟩

/-- `if Can_decrypt(…)`: the attribute `dec` is `'on'`, so the object's template is not `trT`. -/
theorem r36_ok : RuleInvR P ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111111121111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : encPub σ.«m.1» σ.«k.2» tr ∧ objOk σ.«v.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111111121111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111111121111]⟩⟩
  rule_concs ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111111121111
  have hx := hP.2.2.2.1 _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, a, hv, ha, hk⟩ := h1.2
  rw [hv, app_tem] at hx
  refine ⟨pub_later hle h1.1, k, a, hv, ?_, kInv_later hle hk⟩
  rcases ha with rfl | rfl | rfl
  · rw [attdec_trT] at hx; exact absurd hx (pub_ne (by decide))
  · exact .inl rfl
  · exact .inr rfl⟩

/-- **`if key(v) = k`** (`predicate_eq`): the ciphertext is under the object's key, a usage key (an honest
    encryption has the plaintext of a logged `EncUsing`) or an untrusted, public key. -/
theorem r38_ok : RuleInvR P ifkeyvk_0_11111111211111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : encPub σ.«m.1» σ.«k.2» tr ∧ objUE σ.«v.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifkeyvk_0_11111111211111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifkeyvk_0_11111111211111]⟩⟩
  rule_concs ifkeyvk_0_11111111211111
  have he := hP.2.1 _ _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, a, hv, ha, hk⟩ := objUE_later hle h1.2
  rw [hv, app_key] at he
  have hc : encPub σ.«m.1» k tr' := by rw [he]; exact pub_later hle h1.1
  rcases ha with rfl | rfl
  · obtain ⟨-, -, hp⟩ := encPub_honest sens_us hk hc
    obtain ⟨i, k', hi⟩ := hp.2 rfl
    obtain ⟨ri, -, -, hmp⟩ := act_inv hinv' hi
    exact pub_later (Trace.prefix_le _ _) hmp
  · exact encPub_pubkey (kInv_unt_pub hk) hc⟩

theorem r41_ok : RuleInv outm_0_1111111121111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : σ.«m.1».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outm_0_1111111121111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outm_0_1111111121111111
    all_goals trivial
  · intro o ho
    simp only [outm_0_1111111121111111, List.mem_singleton] at ho
    subst ho
    exact pub_later hle h1⟩

/-! ### Encryption -/

theorem r48_ok : RuleInv inLhm_0_111111121 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.«L_h.3», σ.«m.2»⟫)) (by simp [inLhm_0_111111121])
  simp only [Prem.fact, stateInv_In] at h2
  refine ⟨by simp [eventInv_mkInstance, inLhm_0_111111121, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inLhm_0_111111121]⟩⟩
  rule_concs inLhm_0_111111121
  exact pub_later hle (tuple_args_pub h2 (by simp) σ.«m.2» (by simp))⟩

theorem r50_ok : RuleInvR P lookupobjLhasv_0_11111112111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : σ.«m.2».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupobjLhasv_0_11111112111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupobjLhasv_0_11111112111]⟩⟩
  rule_concs lookupobjLhasv_0_11111112111
  exact ⟨pub_later hle h1, lookup_obj hinv' hP (actionAt_of_loggedAt hlog (List.mem_cons_self ..))⟩⟩

/-- `if Can_encrypt(…)`: the attribute `enc` is `'on'`, so the template is not `trT`. -/
theorem r52_ok : RuleInvR P ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111121111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : σ.«m.2».Publishable tr ∧ objOk σ.«v.2» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111121111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111121111]⟩⟩
  rule_concs ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111121111
  have hx := hP.2.2.2.2.1 _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, a, hv, ha, hk⟩ := h1.2
  rw [hv, app_tem] at hx
  refine ⟨pub_later hle h1.1, k, a, hv, ?_, kInv_later hle hk⟩
  rcases ha with rfl | rfl | rfl
  · rw [attenc_trT] at hx; exact absurd hx (pub_ne (by decide))
  · exact .inl rfl
  · exact .inr rfl⟩

/-- `event EncUsing(key(v), m)`: `m` is publishable. -/
theorem r54_ok : RuleInv eventEncUsingkeyvm_0_1111111211111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : σ.«m.2».Publishable tr ∧ objUE σ.«v.2» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ hlog => ⟨?_, by simp [eventEncUsingkeyvm_0_1111111211111]⟩⟩
  · simp only [eventEncUsingkeyvm_0_1111111211111, List.mem_singleton] at ha
    subst ha
    exact h1.1
  · rule_concs eventEncUsingkeyvm_0_1111111211111
    obtain ⟨i, hi⟩ := actionAt_of_logged hlog (List.mem_cons_self ..)
    exact ⟨pub_later hle h1.1, objUE_later hle h1.2, i, _, hi⟩⟩

/-- **`out(senc(m, key(v)))`**: under a usage key, an honest encryption (with the logged `EncUsing`);
    under an untrusted key, of publishable values. -/
theorem r55_ok : RuleInv outsencmkeyv_0_11111112111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : σ.«m.2».Publishable tr ∧ objUE σ.«v.2» tr ∧ EncLogged σ.«m.2» tr.erase :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outsencmkeyv_0_11111112111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outsencmkeyv_0_11111112111111
    all_goals trivial
  · intro o ho
    simp only [outsencmkeyv_0_11111112111111, List.mem_singleton] at ho
    subst ho
    obtain ⟨hm, ⟨k, a, hv, ha, hk⟩, hl⟩ := h1
    rw [hv, app_key, hsenc]
    have hm' := pub_later hle hm
    have hk' := kInv_later hle hk
    rcases ha with rfl | rfl
    · refine senc_publishable hm'.1 hk'.1 (.inl ⟨fun trL hleL _ => hm'.2 trL hleL (Label.isCorrupt_pub _), ?_⟩)
      show AppPreds.encPred (Bytes.usage k tr') σ.«m.2» tr'
      rw [kInv_usage sens_us hk']
      exact ⟨fun he => absurd (keyUsage_inj he) tmpl_ne_tr_us, fun _ => hl.later (Trace.erase.mono _ _ hle)⟩
    · exact senc_publishable hm'.1 hk'.1 (.inr ⟨hm', kInv_unt_pub hk'⟩)⟩

/-! ### Wrapping -/

theorem r63_ok : RuleInvR P lookupobjhasv_0_1111112111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  refine ⟨by simp [eventInv_mkInstance, lookupobjhasv_0_1111112111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupobjhasv_0_1111112111]⟩⟩
  rule_concs lookupobjhasv_0_1111112111
  exact lookup_obj hinv' hP (actionAt_of_loggedAt hlog (List.mem_cons_self ..))⟩

theorem r65_ok : RuleInvR P lookupobjhasv_0_11111121111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : objOk σ.«v1.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupobjhasv_0_11111121111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupobjhasv_0_11111121111]⟩⟩
  rule_concs lookupobjhasv_0_11111121111
  exact ⟨objOk_later hle h1, lookup_obj hinv' hP (actionAt_of_loggedAt hlog (List.mem_cons_self ..))⟩⟩

/-- `if Can_wrap(…)`: the attribute `wrap` of the wrapping key is `'on'`: its template is `trT`. -/
theorem r67_ok : RuleInvR P ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111211111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : objOk σ.«v1.1» tr ∧ objOk σ.«v2.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111211111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111211111]⟩⟩
  rule_concs ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111211111
  obtain ⟨⟨hx, -⟩, -⟩ := hP.2.2.2.2.2.1 _ _ _ _ _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, a, hv, ha, hk⟩ := h1.1
  rw [hv, app_tem] at hx
  rcases ha with rfl | rfl | rfl
  · exact ⟨⟨k, hv, kInv_later hle hk⟩, objOk_later hle h1.2⟩
  · rw [attwrap_usT] at hx; exact absurd hx (pub_ne (by decide))
  · rw [attwrap_untT] at hx; exact absurd hx (pub_ne (by decide))⟩

/-- `lookup <'F_template', attwt(tem(v1))> as wt`: the template `usT`, named `'usage'` by `trT`. -/
theorem r69_ok : RuleInvR P lookupFtemplateattwttemvaswt_0_1111112111111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : objA trT σ.«v1.1» tr ∧ objOk σ.«v2.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupFtemplateattwttemvaswt_0_1111112111111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupFtemplateattwttemvaswt_0_1111112111111]⟩⟩
  rule_concs lookupFtemplateattwttemvaswt_0_1111112111111
  have hl := lookup_tmpl hinv' hP (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, hv, -⟩ := h1.1
  rw [hv, app_tem, attwt_trT] at hl
  exact ⟨objA_later hle h1.1, objOk_later hle h1.2, usage_of_lookup hl⟩⟩

/-- `if Permits(wt, tem(v2))`: the wrapped key's template is `usT`. -/
theorem r71_ok : RuleInvR P ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_11111121111111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : objA trT σ.«v1.1» tr ∧ objOk σ.«v2.1» tr ∧ σ.«wt.1» = usT := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_11111121111111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_11111121111111]⟩⟩
  rule_concs ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_11111121111111
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩ :=
    hP.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨hv1, ⟨k, a, hv, -, hk⟩, hwt⟩ := h1
  simp only [hwt, hv, app_tem] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have ha := permits_inv (.inr (.inl rfl)) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  subst ha
  exact ⟨objA_later hle hv1, k, hv, kInv_later hle hk⟩⟩

/-- **`out(senc(key(v2), key(v1)))`**: an honest encryption under a trusted key, of a usage key. -/
theorem r74_ok : RuleInv outsenckeyvkeyv_0_1111112111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : objA trT σ.«v1.1» tr ∧ objA usT σ.«v2.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outsenckeyvkeyv_0_1111112111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outsenckeyvkeyv_0_1111112111111111
    all_goals trivial
  · intro o ho
    simp only [outsenckeyvkeyv_0_1111112111111111, List.mem_singleton] at ho
    subst ho
    obtain ⟨⟨k1, hv1, hk1⟩, ⟨k2, hv2, hk2⟩⟩ := h1
    rw [hv1, hv2, app_key, app_key, hsenc]
    have hk1' := kInv_later hle hk1
    have hk2' := kInv_later hle hk2
    refine senc_publishable hk2'.1 hk1'.1 (.inl ⟨?_, ?_⟩)
    · rw [hk1'.2.1]; exact fun _ _ h => absurd sens_tr h
    · show AppPreds.encPred (Bytes.usage k1 tr') k2 tr'
      rw [kInv_usage sens_tr hk1']
      exact ⟨fun _ => ⟨hk2'.2.1, kInv_usage sens_us hk2'⟩, fun he => absurd (keyUsage_inj he).symm tmpl_ne_tr_us⟩⟩

/-! ### Unwrapping -/

theorem r83_ok : RuleInv inLhsencmkatts_0_1111121 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.«L_h.4», senc(σ.«m.3», σ.«k.3»), σ.«atts.2»⟫)) (by simp [inLhsencmkatts_0_1111121])
  simp only [Prem.fact, stateInv_In] at h2
  refine ⟨by simp [eventInv_mkInstance, inLhsencmkatts_0_1111121, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inLhsencmkatts_0_1111121]⟩⟩
  rule_concs inLhsencmkatts_0_1111121
  have h3 := tuple_args_pub h2 (by simp) (senc(σ.«m.3», σ.«k.3»)) (by simp)
  rw [hsenc] at h3
  exact pub_later hle h3⟩

theorem r85_ok : RuleInvR P lookupobjLhasv_0_111112111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : encPub σ.«m.3» σ.«k.3» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupobjLhasv_0_111112111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupobjLhasv_0_111112111]⟩⟩
  rule_concs lookupobjLhasv_0_111112111
  exact ⟨pub_later hle h1, lookup_obj hinv' hP (actionAt_of_loggedAt hlog (List.mem_cons_self ..))⟩⟩

/-- `if Can_unwrap(…)`: the attribute `unwrap` is `'on'`: the template is `trT`. -/
theorem r87_ok : RuleInvR P ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111121111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : encPub σ.«m.3» σ.«k.3» tr ∧ objOk σ.«v.3» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111121111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111121111]⟩⟩
  rule_concs ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111121111
  have hx := hP.2.2.2.2.2.2.2.1 _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, a, hv, ha, hk⟩ := h1.2
  rw [hv, app_tem] at hx
  rcases ha with rfl | rfl | rfl
  · exact ⟨pub_later hle h1.1, k, hv, kInv_later hle hk⟩
  · rw [attunwrap_usT] at hx; exact absurd hx (pub_ne (by decide))
  · rw [attunwrap_untT] at hx; exact absurd hx (pub_ne (by decide))⟩

/-- **`if key(v) = k`**: the ciphertext is under a trusted key, so it is an honest encryption of a usage
    key. -/
theorem r89_ok : RuleInvR P ifkeyvk_0_11111211111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : encPub σ.«m.3» σ.«k.3» tr ∧ objA trT σ.«v.3» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifkeyvk_0_11111211111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifkeyvk_0_11111211111]⟩⟩
  rule_concs ifkeyvk_0_11111211111
  have he := hP.2.1 _ _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, hv, hk⟩ := objA_later hle h1.2
  rw [hv, app_key] at he
  have hc : encPub σ.«m.3» k tr' := by rw [he]; exact pub_later hle h1.1
  obtain ⟨hm, -, hp⟩ := encPub_honest sens_tr hk hc
  obtain ⟨hl, hu⟩ := hp.1 rfl
  exact ⟨⟨hm, hl, .inl hu⟩, objA_later hle h1.2⟩⟩

/-- `lookup <'F_template', attut(tem(v))> as ut`: the template `usT`. -/
theorem r91_ok : RuleInvR P lookupFtemplateattuttemvasut_0_111112111111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : kInv σ.«m.3» usT tr ∧ objA trT σ.«v.3» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupFtemplateattuttemvasut_0_111112111111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupFtemplateattuttemvasut_0_111112111111]⟩⟩
  rule_concs lookupFtemplateattuttemvasut_0_111112111111
  have hl := lookup_tmpl hinv' hP (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, hv, -⟩ := h1.2
  rw [hv, app_tem, attut_trT] at hl
  exact ⟨kInv_later hle h1.1, usage_of_lookup hl⟩⟩

/-- `if Permits(ut, atts)`: the imported key gets the template `usT`. -/
theorem r93_ok : RuleInvR P ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_1111121111111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : kInv σ.«m.3» usT tr ∧ σ.«ut.1» = usT := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_1111121111111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_1111121111111]⟩⟩
  rule_concs ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_1111121111111
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩ :=
    hP.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  simp only [h1.2] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  exact ⟨kInv_later hle h1.1, permits_inv (.inr (.inl rfl)) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9⟩⟩

/-- `new h2`: a public handle. -/
theorem r95_ok : RuleInv newh_0_11111211111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 : kInv σ.«m.3» usT tr ∧ σ.«atts.2» = usT := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newh_0_11111211111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newh_0_11111211111111]⟩⟩
  rule_concs newh_0_11111211111111
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨kInv_later hle h1.1, h1.2, pub_of_label hi hl⟩⟩

/-- `insert <'obj', h2>, <m, atts>`: a usage key with the template `usT`. -/
theorem r96_ok : RuleInv insertobjhmatts_0_111112111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : kInv σ.«m.3» usT tr ∧ σ.«atts.2» = usT ∧ σ.«h2.2».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ => ⟨?_, by simp [insertobjhmatts_0_111112111111111]⟩⟩
  · simp only [insertobjhmatts_0_111112111111111, List.mem_singleton] at ha
    subst ha
    exact ⟨fun n hn => absurd (pair_inj.1 hn).1 (pub_ne (by decide)),
      fun _ _ => ⟨σ.«m.3», σ.«atts.2», rfl, .inr (.inl h1.2.1), h1.2.1 ▸ h1.1⟩⟩
  · rule_concs insertobjhmatts_0_111112111111111
    exact pub_later hle h1.2.2⟩

theorem r102_ok : RuleInv outh_0_111112111111111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : σ.«h2.2».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outh_0_111112111111111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outh_0_111112111111111111111
    all_goals trivial
  · intro o ho
    simp only [outh_0_111112111111111111111, List.mem_singleton] at ho
    subst ho
    exact pub_later hle h1⟩

/-! ### Reading a key's value -/

theorem r113_ok : RuleInvR P lookupobjLhasv_0_11112111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  refine ⟨by simp [eventInv_mkInstance, lookupobjLhasv_0_11112111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupobjLhasv_0_11112111]⟩⟩
  rule_concs lookupobjLhasv_0_11112111
  exact lookup_obj hinv' hP (actionAt_of_loggedAt hlog (List.mem_cons_self ..))⟩

/-- `if Can_get_keyvalue(…)`: the attribute `sens` is `'off'`: the template is `untT`. -/
theorem r115_ok : RuleInvR P ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111121111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : objOk σ.«v.4» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111121111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111121111]⟩⟩
  rule_concs ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111121111
  have hx := hP.2.2.2.2.2.2.2.2.2 _ _ (actionAt_of_loggedAt hlog (List.mem_cons_self ..))
  obtain ⟨k, a, hv, ha, hk⟩ := h1
  rw [hv, app_tem] at hx
  rcases ha with rfl | rfl | rfl
  · rw [sens_tr] at hx; exact absurd hx (pub_ne (by decide))
  · rw [sens_us] at hx; exact absurd hx (pub_ne (by decide))
  · exact ⟨k, hv, kInv_later hle hk⟩⟩

/-- `out(key(v))`: an untrusted key, publishable. -/
theorem r118_ok : RuleInv outkeyv_0_11112111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : objA untT σ.«v.4» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outkeyv_0_11112111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outkeyv_0_11112111111
    all_goals trivial
  · intro o ho
    simp only [outkeyv_0_11112111111, List.mem_singleton] at ho
    subst ho
    obtain ⟨k, hv, hk⟩ := h1
    rw [hv, app_key]
    exact kInv_unt_pub (kInv_later hle hk)⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, r0_ok.toR⟩
  · exact ⟨_, r1_ok.toR⟩
  · exact ⟨_, r2_ok.toR⟩
  · exact ⟨_, r3_ok.toR⟩
  · exact ⟨_, r4_ok.toR⟩
  · exact ⟨_, r5_ok.toR⟩
  · exact ⟨_, r6_ok.toR⟩
  · exact ⟨_, r7_ok.toR⟩
  · exact ⟨_, r8_ok.toR⟩
  · exact ⟨_, r9_ok.toR⟩
  · exact ⟨_, r10_ok.toR⟩
  · exact ⟨_, r11_ok.toR⟩
  · exact ⟨_, r12_ok.toR⟩
  · exact ⟨_, r13_ok.toR⟩
  · exact ⟨_, r14_ok.toR⟩
  · exact ⟨_, r15_ok.toR⟩
  · exact ⟨_, r16_ok⟩
  · exact ⟨_, r17_ok.toR⟩
  · exact ⟨_, r18_ok⟩
  · exact ⟨_, r19_ok.toR⟩
  · exact ⟨_, r20_ok.toR⟩
  · exact ⟨_, r21_ok.toR⟩
  · exact ⟨_, r22_ok.toR⟩
  · exact ⟨_, r23_ok.toR⟩
  · exact ⟨_, r24_ok.toR⟩
  · exact ⟨_, r25_ok.toR⟩
  · exact ⟨_, r26_ok.toR⟩
  · exact ⟨_, r27_ok.toR⟩
  · exact ⟨_, r28_ok.toR⟩
  · exact ⟨_, r29_ok.toR⟩
  · exact ⟨_, r30_ok.toR⟩
  · exact ⟨_, r31_ok.toR⟩
  · exact ⟨_, r32_ok.toR⟩
  · exact ⟨_, r33_ok.toR⟩
  · exact ⟨_, r34_ok⟩
  · exact ⟨_, r35_ok.toR⟩
  · exact ⟨_, r36_ok⟩
  · exact ⟨_, r37_ok.toR⟩
  · exact ⟨_, r38_ok⟩
  · exact ⟨_, r39_ok.toR⟩
  · exact ⟨_, r40_ok.toR⟩
  · exact ⟨_, r41_ok.toR⟩
  · exact ⟨_, r42_ok.toR⟩
  · exact ⟨_, r43_ok.toR⟩
  · exact ⟨_, r44_ok.toR⟩
  · exact ⟨_, r45_ok.toR⟩
  · exact ⟨_, r46_ok.toR⟩
  · exact ⟨_, r47_ok.toR⟩
  · exact ⟨_, r48_ok.toR⟩
  · exact ⟨_, r49_ok.toR⟩
  · exact ⟨_, r50_ok⟩
  · exact ⟨_, r51_ok.toR⟩
  · exact ⟨_, r52_ok⟩
  · exact ⟨_, r53_ok.toR⟩
  · exact ⟨_, r54_ok.toR⟩
  · exact ⟨_, r55_ok.toR⟩
  · exact ⟨_, r56_ok.toR⟩
  · exact ⟨_, r57_ok.toR⟩
  · exact ⟨_, r58_ok.toR⟩
  · exact ⟨_, r59_ok.toR⟩
  · exact ⟨_, r60_ok.toR⟩
  · exact ⟨_, r61_ok.toR⟩
  · exact ⟨_, r62_ok.toR⟩
  · exact ⟨_, r63_ok⟩
  · exact ⟨_, r64_ok.toR⟩
  · exact ⟨_, r65_ok⟩
  · exact ⟨_, r66_ok.toR⟩
  · exact ⟨_, r67_ok⟩
  · exact ⟨_, r68_ok.toR⟩
  · exact ⟨_, r69_ok⟩
  · exact ⟨_, r70_ok.toR⟩
  · exact ⟨_, r71_ok⟩
  · exact ⟨_, r72_ok.toR⟩
  · exact ⟨_, r73_ok.toR⟩
  · exact ⟨_, r74_ok.toR⟩
  · exact ⟨_, r75_ok.toR⟩
  · exact ⟨_, r76_ok.toR⟩
  · exact ⟨_, r77_ok.toR⟩
  · exact ⟨_, r78_ok.toR⟩
  · exact ⟨_, r79_ok.toR⟩
  · exact ⟨_, r80_ok.toR⟩
  · exact ⟨_, r81_ok.toR⟩
  · exact ⟨_, r82_ok.toR⟩
  · exact ⟨_, r83_ok.toR⟩
  · exact ⟨_, r84_ok.toR⟩
  · exact ⟨_, r85_ok⟩
  · exact ⟨_, r86_ok.toR⟩
  · exact ⟨_, r87_ok⟩
  · exact ⟨_, r88_ok.toR⟩
  · exact ⟨_, r89_ok⟩
  · exact ⟨_, r90_ok.toR⟩
  · exact ⟨_, r91_ok⟩
  · exact ⟨_, r92_ok.toR⟩
  · exact ⟨_, r93_ok⟩
  · exact ⟨_, r94_ok.toR⟩
  · exact ⟨_, r95_ok.toR⟩
  · exact ⟨_, r96_ok.toR⟩
  · exact ⟨_, r97_ok.toR⟩
  · exact ⟨_, r98_ok.toR⟩
  · exact ⟨_, r99_ok.toR⟩
  · exact ⟨_, r100_ok.toR⟩
  · exact ⟨_, r101_ok.toR⟩
  · exact ⟨_, r102_ok.toR⟩
  · exact ⟨_, r103_ok.toR⟩
  · exact ⟨_, r104_ok.toR⟩
  · exact ⟨_, r105_ok.toR⟩
  · exact ⟨_, r106_ok.toR⟩
  · exact ⟨_, r107_ok.toR⟩
  · exact ⟨_, r108_ok.toR⟩
  · exact ⟨_, r109_ok.toR⟩
  · exact ⟨_, r110_ok.toR⟩
  · exact ⟨_, r111_ok.toR⟩
  · exact ⟨_, r112_ok.toR⟩
  · exact ⟨_, r113_ok⟩
  · exact ⟨_, r114_ok.toR⟩
  · exact ⟨_, r115_ok⟩
  · exact ⟨_, r116_ok.toR⟩
  · exact ⟨_, r117_ok.toR⟩
  · exact ⟨_, r118_ok.toR⟩
  · exact ⟨_, r119_ok.toR⟩
  · exact ⟨_, r120_ok.toR⟩
  · exact ⟨_, r121_ok.toR⟩
  · exact ⟨_, r122_ok.toR⟩

/-! ## The lemma -/

/-- **`cannot_obtain_key`**: a key `k` of `NewKey(h, k, 'on')` has the label of attributes whose `sens`
    is `'on'`, which is never corrupt; `K(k)` would make it publishable. -/
theorem cannot_obtain_key_proof : cannot_obtain_key := by
  rintro tr h hlin ⟨hr0, -, hr2, -, hr4, -, hr6, -, hr8, -, hr10, -, hr12, -, hr14, -, hsetin, -, hpeq, -⟩
    ⟨i, j, hh, k, hNK, hK⟩
  obtain ⟨trP, rfl, hinv⟩ :=
    invariant_of_restricted rules P P_closed rules_ok _ h ⟨hsetin, hpeq, hr0, hr2, hr4, hr6, hr8, hr10, hr12, hr14⟩
  obtain ⟨ri, -, -, hki, a, hkl, hs⟩ := act_inv hinv hNK
  obtain ⟨-, hc⟩ := known_corrupt hinv hK
  have hwf := Bytes.wellFormed_of_invariant _ _ hki
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ (known_corrupt hinv hK).1), ← label_trP hwf, hkl] at hc
  exact hc hs.symm

end PKCS11TemplatePolicy

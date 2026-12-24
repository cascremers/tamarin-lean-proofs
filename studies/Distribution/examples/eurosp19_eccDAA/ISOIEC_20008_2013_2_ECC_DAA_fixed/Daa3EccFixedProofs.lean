/-
  Design document §14 item 37 (D221, D222): the lemmas `weak_agreement`, `ni_agreement` and
  `secrecy_cre` of `examples/eurosp19-eccDAA/ISOIEC_20008_2013_2_ECC_DAA.fixed.spthy`, proven with Bob
  DyLean's methodology, without hypotheses. (`Distribution/examples/eurosp19_eccDAA/ISOIEC_20008_2013_2_ECC_DAA_fixed/Daa2EccFixedProofs.lean` proves the theory's
  other all-traces lemmas with coarser labels.)

  **Labels of `multp` (D221).** `multp` and `s` get the role `kdf`: `multp(x, y)` is corrupt if both
  arguments are (the attacker multiplies what it knows), or if the protocol's part `multpL x y` is.
  That part depends on both arguments; it is corrupt for the values the protocol publishes, and for the
  credential parts that a revealed endorsement key exposes:
  * `multp(~l, X)` of a signature: `~l` is the randomizer of an `AS_SIGN_ONE` step (the fresh value two
    positions before its event) and `X` a part of a credential that the AS stored (`!F_ASCre`);
  * `Q2 = multp(P1, tsk)` and `K = multp(tsk, ~J)`: a fresh value times a `PRF` value;
  * `multp(v, tsk)` of the join response, `v = H2(pk(k), …)`: `k` is the endorsement key that the
    `PS_JOIN_ONE` step that generated `tsk`'s seed read (`!F_PSEk(PS, k)`);
  * `B = multp(isk, A)` and `multp(multp(cr, isk), Q2)` of a credential `<'creI', A, B, C>` that the issuer
    issued to a platform (`Running(PS, I, …)`) whose endorsement key is revealed (`RevealEK(PS)`).
  `s(r, tsk)` is public. All other user symbols are generic nodes. The seven equations keep
  publishability by the theory's proof (`App.attackerPublishable_obl`, D213): their right-hand sides are
  constants, or arguments of a generic node `H2(…)`/`H4(…)` that the left-hand side shows as the first
  argument of a `multp` whose protocol part is never corrupt for that shape.

  **Keys.** The issuer's key is corrupt once `IssuerKeyReveal(I)` is logged, a platform's endorsement key
  once `RevealEK(PS)` is, and its DAA key `tsk = PRF(~DAASeed, Ki, ~cnt)` (by its seed) once
  `RevealTsk(PS)` is. Every other fresh value is public.

  **The argument** (Tamarin's): a `Commit(I, PS, <'creI', A, B, C>)` passed `verifyCre`, so
  `B = multp(isk, A)`, `A = multp(cr, P1)`, `C = plus(B, multp(multp(cr, isk), multp(P1, tsk)))` with
  `PS`'s `tsk`. The credential is the issuer's for `PS` (`Running(PS, I, n)`), or `PS`'s endorsement key is
  revealed, or the attacker knows `A`, `B` and `C`. Then it knows `B`: the issuer's key is revealed, or the
  credential was issued to a platform `PS'` with a revealed endorsement key; and it knows
  `multp(multp(cr, isk), multp(P1, tsk))`, so the issuer issued a credential for `Q2 = multp(P1, tsk)` to a
  platform `PS''`, whose check `v = vPrime` (restriction `equality`) needed `multp(v'', tsk)` for
  `v'' = H2(pk(ek''), …)` with `PS''`'s endorsement key: either `tsk` is revealed, or `PS` published it,
  and then `ek''` is `PS`'s key and `PS'' = PS`. So `Running(PS, I, n)` is logged.
-/
import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_fixed.DaaEccFixed
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DeepEqs

open DY Tamarin
open Tamarin.Notation

-- the printed copy (`scripts/gen_daa3_copies.py`) drops the `let` names from the `simp` lists
set_option linter.unusedSimpArgs false

namespace ISOIEC_20008_2013_2_ECC_DAA_FIXED

namespace Auth3

#tamarin_proof_traces roles [("multp", .kdf), ("s", .kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- The usage of a platform's endorsement key (it names the platform). -/
def ekU (PS : Bytes) : Usage := { type := "DaaEK", tag := "", data := some PS }
/-- The usage of the issuer's key (it names the issuer). -/
def iskU (I : Bytes) : Usage := { type := "DaaISK", tag := "", data := some I }

theorem ekU_inj {a b : Bytes} (h : ekU a = ekU b) : a = b := by
  simp only [ekU, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h
theorem iskU_inj {a b : Bytes} (h : iskU a = iskU b) : a = b := by
  simp only [iskU, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- A platform's endorsement key: corrupt once `RevealEK(PS)` is logged. -/
def ekL (PS : Bytes) : Label where
  IsCorrupt tr := ∃ r, ActionAt tr r (LAction.user (Action.RevealEK PS))
  isCorrupt_mono _ _ hle := fun ⟨r, h⟩ => ⟨r, actionAt_later hle h⟩

/-- The issuer's key: corrupt once `IssuerKeyReveal(I)` is logged. -/
def iskL (I : Bytes) : Label where
  IsCorrupt tr := ∃ r, ActionAt tr r (LAction.user (Action.IssuerKeyReveal I))
  isCorrupt_mono _ _ hle := fun ⟨r, h⟩ => ⟨r, actionAt_later hle h⟩

/-- A platform's DAA key (its seed): corrupt once `RevealTsk(PS)` is logged. -/
def tskL (PS : Bytes) : Label where
  IsCorrupt tr := ∃ r, ActionAt tr r (LAction.user (Action.RevealTsk PS))
  isCorrupt_mono _ _ hle := fun ⟨r, h⟩ => ⟨r, actionAt_later hle h⟩

/-- The issuer's credential message `<'creI', A, B, C>`. -/
def creI (A B C : Bytes) : Bytes := node "pair" [pub "creI", node "pair" [A, node "pair" [B, C]]]

/-- `x` is the randomizer `~l` of an `AS_SIGN_ONE` step: its second fresh value, two positions before
    the step's event. -/
def SignRand (tr : ExecTrace) (x : Bytes) : Prop :=
  ∃ p, x = freshAt p ∧ ∃ ri : RuleInstance Action, tr.EventLoggedAt ri (p + 2) ∧ ri.rule = "AS_SIGN_ONE"

/-- `y` is a part `A`, `B`, `C` or `D` of a credential `<A, B, C, D>` that an AS stored. -/
def CredPart (tr : ExecTrace) (y : Bytes) : Prop :=
  ∃ AS PS A B C D, Stored tr (Fact.F_ASCre AS PS (node "pair" [A, node "pair" [B, node "pair" [C, D]]])) ∧
    (y = A ∨ y = B ∨ y = C ∨ y = D)

/-- `seed` is the `~DAASeed` of a `PS_JOIN_ONE` step (its first fresh value, three positions before its
    event) that read `!F_PSEk(PS, k)`. -/
def SeedOf (tr : ExecTrace) (k seed : Bytes) : Prop :=
  ∃ p, seed = freshAt p ∧ ∃ ri : RuleInstance Action, tr.EventLoggedAt ri (p + 3) ∧ ri.rule = "PS_JOIN_ONE" ∧
    ∃ h ∈ ri.persistent, ∃ PS, (tr.at? h : Option (StE Fact)) = some ⟨LFact.user (Fact.F_PSEk PS k)⟩

theorem eventLoggedAt_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {ri : RuleInstance Action} {i : Nat}
    (h : tr1.EventLoggedAt ri i) : tr2.EventLoggedAt ri i := Trace.EventLoggedAt.mono ri i tr1 tr2 hle h

theorem at_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {h : Nat} {f : LFact Fact}
    (hh : (tr1.at? h : Option (StE Fact)) = some ⟨f⟩) : (tr2.at? h : Option (StE Fact)) = some ⟨f⟩ := by
  have := Trace.at?.mono (EntryT := StE Fact) tr1 tr2 h hle
  rw [hh] at this
  exact this

/-- **The protocol's part of the label of `multp(x, y)`** (D221). -/
def multpL (x y : Bytes) : Label where
  IsCorrupt tr :=
    (SignRand tr x ∧ CredPart tr y) ∨
    (isFresh x = true ∧ ∃ a b c, y = node "PRF" [a, b, c]) ∨
    ((∃ a b c, x = node "PRF" [a, b, c]) ∧ isFresh y = true) ∨
    (∃ k rest seed Ki cnt, x = node "H2" (node "pk" [k] :: rest) ∧ y = node "PRF" [seed, Ki, cnt] ∧
      SeedOf tr k seed) ∨
    (isFresh x = true ∧ ∃ PS I C j r,
      ActionAt tr j (LAction.user (Action.Running PS I (creI y (node "multp" [x, y]) C))) ∧
      ActionAt tr r (LAction.user (Action.RevealEK PS))) ∨
    ((∃ a b, x = node "multp" [a, b]) ∧ ∃ PS I A B j r,
      ActionAt tr j (LAction.user (Action.Running PS I (creI A B (node "plus" [B, node "multp" [x, y]])))) ∧
      ActionAt tr r (LAction.user (Action.RevealEK PS)))
  isCorrupt_mono tr1 tr2 hle := by
    rintro (⟨⟨p, hx, ri, hri, hn⟩, ⟨AS, PS, A, B, C, D, hs, hy⟩⟩ | h | h |
      ⟨k, rest, seed, Ki, cnt, hx, hy, p, hs, ri, hri, hn, h, hh, PS, hat⟩ |
      ⟨hx, PS, I, C, j, r, hj, hr⟩ | ⟨hx, PS, I, A, B, j, r, hj, hr⟩)
    · exact .inl ⟨⟨p, hx, ri, eventLoggedAt_later hle hri, hn⟩, ⟨AS, PS, A, B, C, D, hs.later hle, hy⟩⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl ⟨k, rest, seed, Ki, cnt, hx, hy, p, hs, ri, eventLoggedAt_later hle hri, hn, h, hh,
        PS, at_later hle hat⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨hx, PS, I, C, j, r, actionAt_later hle hj, actionAt_later hle hr⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨hx, PS, I, A, B, j, r, actionAt_later hle hj, actionAt_later hle hr⟩))))

/-- A credential encrypted under `PS`'s endorsement key was issued to `PS` by the issuer `I` of its key
    `isk`, which logged `Running(PS, I, m)`. -/
def CreOK [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (PS m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ cre, m = ⟪pub "creI", cre⟫ → ∃ I isk cr P1 Q2, isk.WellFormed tr ∧ isk.HasUsage (iskU I) tr ∧
    isk.label tr = iskL I ∧ isFresh cr = true ∧
    cre = node "pair" [node "multp" [cr, P1], node "pair" [node "multp" [isk, node "multp" [cr, P1]],
      node "plus" [node "multp" [isk, node "multp" [cr, P1]], node "multp" [node "multp" [cr, isk], Q2]]]] ∧
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Running PS I m))

instance preds : AppPreds where
  encPred u m tr := (∀ x, m = ⟪pub "ISSUER_REQ", x⟫ → x.WellFormed tr ∧ (x.label tr).CanFlow Label.pub tr.erase) ∧
    ∀ PS, u = ekU PS → CreOK PS m tr
  signPred _ _ _ := True
  commit _ := False
  hashPred _ _ := False
  kdfLabel f args := if f = "s" then Label.pub else
    match args with
    | [x, y] => multpL x y
    | _ => Label.secret

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h
    refine ⟨fun x hx => ?_, fun PS hu cre hm => ?_⟩
    rotate_left
    · obtain ⟨I, isk, cr, P1, Q2, hwf, hu, hl, hcr, hc, ⟨j, hj⟩⟩ := h.2 PS hu cre hm
      have hle' := Trace.erase.mono _ _ hle
      exact ⟨I, isk, cr, P1, Q2, Bytes.WellFormed.mono isk tr1 tr2 hle hwf, Bytes.HasUsage.mono isk _ tr1 tr2 hwf hle hu,
        by rw [← Bytes.label.mono isk tr1 tr2 hle hwf]; exact hl, hcr, hc, ⟨j, actionAt_later hle' hj⟩⟩
    obtain ⟨hwf, hc⟩ := h.1 x hx
    exact ⟨Bytes.WellFormed.mono x tr1 tr2 hle hwf, by
      rw [← Bytes.label.mono x tr1 tr2 hle hwf]
      exact Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ hle) hc⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

theorem kdf_multp (x y : Bytes) : AppPreds.kdfLabel "multp" [x, y] = multpL x y := rfl
theorem kdf_s (xs : List Bytes) : AppPreds.kdfLabel "s" xs = Label.pub := rfl

/-! ## Invariants of facts and actions -/

/-- The issuer's key: its label and usage name the issuer, and it is the third fresh value of an
    `ISSUER_SETUP` step (two positions before its event). -/
def iskInv (I k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = iskL I ∧ k.HasUsage (iskU I) tr ∧
    ∃ p, k = freshAt p ∧ ∃ ri : RuleInstance Action, tr.erase.EventLoggedAt ri (p + 2) ∧ ri.rule = "ISSUER_SETUP"

/-- A platform's endorsement key. -/
def ekInv (PS k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = ekL PS ∧ k.HasUsage (ekU PS) tr

/-- A platform's DAA key `tsk = PRF(seed, Ki, cnt)`: the seed has `PS`'s label, and was generated by a
    `PS_JOIN_ONE` step whose endorsement keys are `PS`'s. -/
def tskInv (PS x : Bytes) (tr : ProofTrace) : Prop :=
  ∃ seed Ki cnt, x = node "PRF" [seed, Ki, cnt] ∧ seed.Invariant tr ∧ seed.label tr = tskL PS ∧
    Ki.Publishable tr ∧ cnt.Publishable tr ∧
    ∃ p, seed = freshAt p ∧ ∃ ri : RuleInstance Action, tr.erase.EventLoggedAt ri (p + 3) ∧
      ri.rule = "PS_JOIN_ONE" ∧ ∀ h ∈ ri.persistent, ∃ f, (tr.erase.at? h : Option (StE Fact)) = some ⟨f⟩ ∧
        ∀ PS' k', f = LFact.user (Fact.F_PSEk PS' k') → PS' = PS

/-- A message on the secure channel from `a`: invariant, and publishable and not tagged `'cre'`, unless it
    is a platform's credential `<'cre', <A, B, C, D>>` with `D = multp(tsk, B)` for `a`'s `tsk`, which `a`
    decrypted from a publishable `aenc(<'creI', <A, B, C>>, pk(sk))` under its endorsement key `sk`. -/
def chanInv (a x : Bytes) (tr : ProofTrace) : Prop :=
  x.Invariant tr ∧ ((x.Publishable tr ∧ ∀ y, x ≠ node "pair" [pub "cre", y]) ∨
    ∃ A B C D, x = node "pair" [pub "cre", node "pair" [A, node "pair" [B, node "pair" [C, D]]]] ∧
    ∃ sk tsk, ekInv a sk tr ∧ tskInv a tsk tr ∧ D = node "multp" [tsk, B] ∧
      (node "aenc" [creI A B C, node "pk" [sk]]).Publishable tr)

theorem iskInv_later {I k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : iskInv I k tr1) : iskInv I k tr2 := by
  obtain ⟨h1, h2, h3, p, hp, ri, hri, hn⟩ := h
  obtain ⟨h1, h2, h3⟩ := lift3 hle ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, p, hp, ri, eventLoggedAt_later (Trace.erase.mono _ _ hle) hri, hn⟩

theorem ekInv_later {PS k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ekInv PS k tr1) : ekInv PS k tr2 :=
  lift3 hle h

theorem tskInv_later {PS x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : tskInv PS x tr1) : tskInv PS x tr2 := by
  obtain ⟨seed, Ki, cnt, hx, hi, hl, hK, hc, p, hp, ri, hri, hn, hall⟩ := h
  have hle' := Trace.erase.mono _ _ hle
  refine ⟨seed, Ki, cnt, hx, Bytes.Invariant.mono_fast _ _ _ hle hi,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact hl,
    Bytes.Publishable.mono_fast _ _ _ hle hK, Bytes.Publishable.mono_fast _ _ _ hle hc, p, hp, ri,
    eventLoggedAt_later hle' hri, hn, fun h hh => ?_⟩
  obtain ⟨f, hf, hfp⟩ := hall h hh
  exact ⟨f, at_later hle' hf, hfp⟩

theorem chanInv_later {a x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chanInv a x tr1) :
    chanInv a x tr2 :=
  ⟨Bytes.Invariant.mono_fast x tr1 tr2 hle h.1, h.2.imp (fun ⟨hp, hn⟩ => ⟨Bytes.Publishable.mono_fast x tr1 tr2 hle hp, hn⟩)
    (fun ⟨A, B, C, D, hx, sk, tsk, hsk, ht, hD, hp⟩ => ⟨A, B, C, D, hx, sk, tsk, ekInv_later hle hsk,
      tskInv_later hle ht, hD, Bytes.Publishable.mono_fast _ tr1 tr2 hle hp⟩)⟩

/-- A credential stored by the AS: its fresh parts are publishable. -/
def ascreInv (cre : Bytes) (tr : ProofTrace) : Prop :=
  cre.Invariant tr ∧ ∀ A B C D, cre = node "pair" [A, node "pair" [B, node "pair" [C, D]]] →
    ∀ z ∈ [A, B, C, D], isFresh z = true → z.Publishable tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_S a _ x => chanInv a x tr
    | .Sec a _ x => chanInv a x tr
    | .In_S a _ x => chanInv a x tr
    | .F_IssuerSK I k => iskInv I k tr
    | .F_IssuerPK I p => ∃ k, p = pk(k) ∧ iskInv I k tr
    | .F_IssuerKi _ x => x.Publishable tr
    | .F_IssuerGenerator _ x => x.Publishable tr ∧ isFresh x = true
    | .F_BSN _ x => x.Publishable tr
    | .F_PSEk PS k => ekInv PS k tr
    | .F_PSPkEk PS p => ∃ k, p = pk(k) ∧ ekInv PS k tr
    | .F_PSTsk PS x => tskInv PS x tr
    | .F_ASCre _ _ cre => ascreInv cre tr
    | .St_AS_SIGN_ONE _ _ R S T W J nv m => ∀ x ∈ [R, S, T, W, J, nv, m], x.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Out_S a _ x => exact chanInv_later hle h
    | Sec a _ x => exact chanInv_later hle h
    | In_S a _ x => exact chanInv_later hle h
    | F_IssuerSK I k => exact iskInv_later hle h
    | F_IssuerPK I p => obtain ⟨k, hp, hk⟩ := h; exact ⟨k, hp, iskInv_later hle hk⟩
    | F_IssuerKi _ x => exact Bytes.Publishable.mono_fast x tr1 tr2 hle h
    | F_IssuerGenerator _ x => exact ⟨Bytes.Publishable.mono_fast x tr1 tr2 hle h.1, h.2⟩
    | F_BSN _ x => exact Bytes.Publishable.mono_fast x tr1 tr2 hle h
    | F_PSEk PS k => exact lift3 hle h
    | F_PSPkEk PS p => obtain ⟨k, hp, hk⟩ := h; exact ⟨k, hp, lift3 hle hk⟩
    | F_PSTsk PS x => exact tskInv_later hle h
    | F_ASCre _ _ cre => exact ⟨Bytes.Invariant.mono_fast cre tr1 tr2 hle h.1,
        fun A B C D hc z hz hf => Bytes.Publishable.mono_fast z tr1 tr2 hle (h.2 A B C D hc z hz hf)⟩
    | St_AS_SIGN_ONE _ _ R S T W J nv m => exact fun x hx => Bytes.Publishable.mono_fast x tr1 tr2 hle (h x hx)
    | _ => trivial

/-- What the issuer's `Running(PS, I, n)` says: `n` is a credential `<'creI', A, B, C>` with
    `A = multp(cr, P1)` for the step's fresh `cr` (generated just before the event), `B = multp(isk, A)` for
    `I`'s key, `C = plus(B, multp(multp(cr, isk), Q2))`; the step logs no other `Running`; and once its checks
    pass, `Q2 = multp(P1, tsk)` with a publishable `multp(H2(pk(k), …), tsk)` for `PS`'s endorsement key `k`. -/
def RunD (PS I n : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  1 ≤ tr.length ∧ ∃ cr P1 isk Q2, cr = freshAt (tr.length - 1) ∧
    n = creI (node "multp" [cr, P1]) (node "multp" [isk, node "multp" [cr, P1]])
      (node "plus" [node "multp" [isk, node "multp" [cr, P1]], node "multp" [node "multp" [cr, isk], Q2]]) ∧
    iskInv I isk tr ∧
    (∀ PS' I' n', LAction.user (Action.Running PS' I' n') ∈ acts → PS' = PS ∧ I' = I ∧ n' = n) ∧
    ((∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
      ∃ tsk k rest, Q2 = node "multp" [P1, tsk] ∧
        (node "multp" [node "H2" (node "pk" [k] :: rest), tsk]).Publishable tr ∧ ekInv PS k tr)

/-- What the AS's `Commit(I, PS, <'creI', A, B, C>)` (and `Secret(I, PS, <A, B, C>)`) says, once its check
    `verifyCre(A, B, C, D, ipk) = accept` passes: the credential's shape, with `I`'s key and `PS`'s `tsk`; and
    the issuer issued it to `PS`, or `PS`'s endorsement key or the issuer's key is revealed, or `A`, `B` and
    `C` are publishable. -/
def ComD (I PS A B C : Bytes) (tr : ProofTrace) : Prop :=
  ∃ isk cr P1 tsk, A = node "multp" [cr, P1] ∧ B = node "multp" [isk, A] ∧
    C = node "plus" [B, node "multp" [node "multp" [cr, isk], node "multp" [P1, tsk]]] ∧
    iskInv I isk tr ∧ tskInv PS tsk tr ∧
    ((∃ j, ActionAt tr.erase j (LAction.user (Action.Running PS I (creI A B C)))) ∨ (ekL PS).IsCorrupt tr.erase ∨
      (iskL I).IsCorrupt tr.erase ∨ (A.Publishable tr ∧ B.Publishable tr ∧ C.Publishable tr))

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Commit I PS n => ((∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
          ∃ A B C, n = creI A B C ∧ ComD I PS A B C tr) ∧
        LAction.user (Action.Honest I) ∈ acts ∧ LAction.user (Action.Honest PS) ∈ acts
    | .Secret I PS x => ((∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
          ∃ A B C, x = node "pair" [A, node "pair" [B, C]] ∧ ComD I PS A B C tr) ∧
        LAction.user (Action.Honest I) ∈ acts ∧ LAction.user (Action.Honest PS) ∈ acts
    | .Running PS I n => RunD PS I n acts tr
    | _ => True

/-! ## The trace invariant, and the attacker-knowledge theorem -/

#combine +toplevel into Trace.Invariant, Trace.publishable_of_baseAttackerKnows from
  DY.Network, DY.Random,
  DY.PersistentGlobalState.State (Tamarin.LFact Fact),
  DY.ProtocolEvent (Tamarin.RuleInstance Action)

/-- The theory's seven equations (D212), which the proof shows to keep publishability (D213). -/
def userEq (r : Semantics.RRule) : Bool :=
  match r.lhs with
  | .app f _ => ["verifyMAC", "calcU", "verifyCre", "verifyBlindCre", "calcR1", "calcR2", "checkAnon"].contains f
  | .var _ => false

/-- Without the seven equations, the theory's equations are the builtins'. -/
theorem sig_knownO : KnownEqs (((sig.keep (fun r => !userEq r)).keep keepDeep).keep keepB) :=
  KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

instance : DHDrop := ⟨fun tr _ => dhDropAt_default (fun _ => rfl) tr⟩

instance : BPDrop := ⟨fun _ _ => Or.inl rfl⟩

theorem blindSyms_eqO : ((sig.keep (fun r => !userEq r)).keep keepDeep).blindSyms = [] := by decide

/-! ### The seven equations keep publishability (D213's obligation) -/

theorem isFresh_node (f : String) (args : List Bytes) : isFresh (node f args) = false := by
  simp [isFresh, bytes_disjoint.rnd_node]

theorem multp_role : AppRoles.role "multp" = some .kdf := by decide
theorem s_role : AppRoles.role "s" = some .kdf := by decide

/-- The shapes for which the protocol's part of `multp(x, y)` can be corrupt. -/
theorem multpL_shape {x y : Bytes} {trL : ExecTrace} (h : (multpL x y).IsCorrupt trL) :
    isFresh x = true ∨ (∃ a b c, x = node "PRF" [a, b, c]) ∨
    (∃ k rest, x = node "H2" (node "pk" [k] :: rest) ∧ ∃ a b c, y = node "PRF" [a, b, c]) ∨
    ∃ a b, x = node "multp" [a, b] := by
  rcases h with ⟨⟨p, rfl, -⟩, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨k, rest, seed, Ki, cnt, hx, hy, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
  · exact .inl (isFresh_freshAt p)
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr (.inl ⟨k, rest, hx, seed, Ki, cnt, hy⟩))
  · exact .inl hx
  · exact .inr (.inr (.inr hx))

/-- `multp(x, y)` is corrupt only if its protocol part is, or both arguments are. -/
theorem multp_corrupt {x y : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((node "multp" [x, y]).label tr).IsCorrupt trL) :
    (multpL x y).IsCorrupt trL ∨ ((x.label tr).IsCorrupt trL ∧ (y.label tr).IsCorrupt trL) := by
  rcases kdf_corrupt multp_role (by decide) h with h | h
  · exact .inl h
  · exact .inr ⟨h x (by simp), h y (by simp)⟩

/-- A corrupt label flows to the public one. -/
theorem canFlow_of_corrupt {l : Label} {trL : ExecTrace} (h : l.IsCorrupt trL) : l.CanFlow Label.pub trL :=
  fun t hle _ => l.isCorrupt_mono _ t hle h

/-- The arguments of a publishable `multp(x, y)` whose protocol part is not corrupt are publishable. -/
theorem multp_args_pub {x y : Bytes} {tr : ProofTrace} (hp : (node "multp" [x, y]).Publishable tr)
    (hn : ¬ (multpL x y).IsCorrupt tr.erase) : x.Publishable tr ∧ y.Publishable tr := by
  have hi := (node_Invariant_kdf multp_role (by decide) _ _).1 hp.1
  rcases multp_corrupt (corrupt_of_canFlow hp.2) with h | ⟨hx, hy⟩
  · exact absurd h hn
  · exact ⟨⟨hi x (by simp), canFlow_of_corrupt hx⟩, ⟨hi y (by simp), canFlow_of_corrupt hy⟩⟩

/-- The arguments of a `multp` pattern whose first argument is no fresh value, `PRF` or `multp` node, and
    no `H2` node unless the second argument is no `PRF` node: `multpL` is never corrupt for them. -/
def multpSafe : List Semantics.EquationTerm → Bool
  | [.app g _, p2] => !(g == "PRF") && !(g == "multp") &&
      (!(g == "H2") || match p2 with
        | .app h _ => !(h == "PRF")
        | .var _ => false)
  | _ => false

mutual
/-- `q` is `p`, or a pattern reached from `p` through arguments of generic symbols and of `multp` nodes
    whose arguments are `multpSafe`. -/
def reachK (q : Semantics.EquationTerm) : Semantics.EquationTerm → Bool
  | .var n => Semantics.EquationTerm.beq (.var n) q
  | .app g ps => Semantics.EquationTerm.beq (.app g ps) q || (symGeneric g && reachKs q ps) ||
      (g == "multp" && multpSafe ps && reachKs q ps)
def reachKs (q : Semantics.EquationTerm) : List Semantics.EquationTerm → Bool
  | [] => false
  | p :: ps => reachK q p || reachKs q ps
end

/-- An equation whose right-hand side is reached (`reachK`) from an argument of its left-hand side, or has
    only generic symbols with each variable so reached. -/
def eqKdfB (r : Semantics.RRule) : Bool :=
  match r.lhs with
  | .app _ ps => reachKs r.rhs ps || (equationTermGeneric r.rhs && (equationTermVars r.rhs).all fun n => reachKs (.var n) ps)
  | .var _ => false

theorem multpSafe_pub {tr : ProofTrace} (s : Subst) : ∀ {ps : List Semantics.EquationTerm}, multpSafe ps = true →
    (node "multp" (instEquationTerms s ps)).Publishable tr → ∀ a ∈ instEquationTerms s ps, a.Publishable tr
  | [.app g qs, p2], h, hp => by
    simp only [instEquationTerms, instEquationTerm] at hp ⊢
    have hn : ¬ (multpL (node g (instEquationTerms s qs)) (instEquationTerm s p2)).IsCorrupt tr.erase := by
      intro hc
      simp only [multpSafe, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
        Bool.or_eq_true] at h
      obtain ⟨⟨hP, hM⟩, hH⟩ := h
      rcases multpL_shape hc with hf | ⟨a, b, c, he⟩ | ⟨k, rest, he, a, b, c, hy⟩ | ⟨a, b, he⟩
      · rw [isFresh_node] at hf; cases hf
      · exact hP (node_inj he).1
      · have hg := (node_inj he).1
        rcases hH with hH | hH
        · exact hH (by simp [hg])
        · cases p2 using Semantics.EquationTerm.cases with
          | var n => simp at hH
          | app h' qs' =>
            simp only [instEquationTerm] at hy
            simp only [beq_eq_false_iff_ne, ne_eq, Bool.not_eq_true'] at hH
            exact hH (by simpa using (node_inj hy).1)
      · exact hM (node_inj he).1
    obtain ⟨h1, h2⟩ := multp_args_pub hp hn
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h1
    · exact h2

mutual
theorem reachK_pub {tr : ProofTrace} (s : Subst) (q : Semantics.EquationTerm) :
    ∀ (p : Semantics.EquationTerm), reachK q p = true → (instEquationTerm s p).Publishable tr → (instEquationTerm s q).Publishable tr
  | .var n, h, hp => by
    simp only [reachK] at h
    rw [← Semantics.EquationTerm.eq_of_beq h]; exact hp
  | .app g ps, h, hp => by
    simp only [reachK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | ⟨hg, h⟩) | ⟨⟨rfl, hs⟩, h⟩
    · rw [← Semantics.EquationTerm.eq_of_beq h]; exact hp
    · simp only [instEquationTerm] at hp
      exact reachKs_pub s q ps h (generic_args_pub hg hp)
    · simp only [instEquationTerm] at hp
      exact reachKs_pub s q ps h (multpSafe_pub s hs hp)
theorem reachKs_pub {tr : ProofTrace} (s : Subst) (q : Semantics.EquationTerm) :
    ∀ (ps : List Semantics.EquationTerm), reachKs q ps = true → (∀ a ∈ instEquationTerms s ps, a.Publishable tr) → (instEquationTerm s q).Publishable tr
  | [], h, _ => by simp [reachKs] at h
  | p :: ps, h, hp => by
    simp only [reachKs, Bool.or_eq_true] at h
    rcases h with h | h
    · exact reachK_pub s q p h (hp _ (by simp [instEquationTerms]))
    · exact reachKs_pub s q ps h (fun a ha => hp a (by simp only [instEquationTerms]; exact List.mem_cons_of_mem _ ha))
end

/-- **The rewrite of an equation of `eqKdfB` keeps publishability.** -/
theorem rewrite_kdf_pub {tr : ProofTrace} {r : Semantics.RRule} (hg : eqKdfB r = true) {f : String}
    {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b) (h : ∀ a ∈ args, a.Publishable tr) :
    b.Publishable tr := by
  rcases r with ⟨lhs, rhs⟩
  cases lhs using Semantics.EquationTerm.cases with
  | var n => simp [eqKdfB] at hg
  | app d ps =>
    simp only [eqKdfB, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hg
    obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
    rcases hg with hg | ⟨hrhs, hvars⟩
    · exact reachKs_pub s rhs ps hg h
    · exact generic_inst_pub s rhs hrhs (fun n hn => reachKs_pub s (.var n) ps (hvars n hn) h)

/-- The seven equations are of `eqKdfB`. -/
theorem userEq_kdfB : sig.rules.all (fun r => !userEq r || eqKdfB r) = true := by decide

instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows :=
  Tamarin.App.attackerPublishable_obl (fun r => !userEq r) sig_knownO
    (fun _ _ B hB => by rw [blindSyms_eqO] at hB; cases hB)
    (fun _ _ r hr hP f args b hrw hargs => by
      have h := List.all_eq_true.1 userEq_kdfB r hr
      simp only [Bool.not_eq_false'] at hP
      simp only [hP, Bool.not_true, Bool.false_or] at h
      exact rewrite_kdf_pub h hrw hargs)

#combine +toplevel into Bytes.publishable_of_attackerKnows from DY.Literal, DY.Random, App

/-- The invariant of an action logged at `i`, with its siblings. -/
theorem act_inv {trP : ProofTrace} (hinv : trP.Invariant) {i : Nat} {a : Action}
    (h : ActionAt trP.erase i (LAction.user a)) :
    ∃ ri : RuleInstance Action, trP.erase.EventLoggedAt ri i ∧ LAction.user a ∈ ri.actions ∧
      ActInv.inv a ri.actions (trP.prefix i) := by
  obtain ⟨ri, hri, hmem⟩ := h
  exact ⟨ri, hri, hmem, Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem⟩

/-- A value the attacker knows at `k`: publishable then, so its label is corrupt. -/
theorem known_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {k : Nat} {sk : Bytes}
    (hK : ActionAt trP.erase k (LAction.K sk : LAction Action)) :
    sk.Invariant (trP.prefix k) ∧ (sk.label (trP.prefix k)).IsCorrupt trP.erase := by
  obtain ⟨rk, hrk, hmk⟩ := hK
  have hkp : sk.Publishable (trP.prefix k) := Trace.eventInv_of_eventLoggedAt rk k trP hinv hrk _ hmk
  exact ⟨hkp.1, corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP k)) hkp.2)⟩

theorem actionAt_le_length' {T : ProofTrace} {j : Nat} {a : LAction Action} (h : ActionAt T.erase j a) :
    j < T.length := by
  obtain ⟨ri, hri, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt ri j _ hri
  rw [Trace.length_erase] at this
  exact this

/-- A stored fact satisfies its invariant at its position. -/
theorem stored_inv {trP : ProofTrace} (hinv : trP.Invariant) {i : Nat} {f : LFact Fact}
    (h : (trP.erase.at? i : Option (StE Fact)) = some ⟨f⟩) :
    PersistentGlobalState.GlobalStateInv.Invariant f (trP.prefix i) := by
  have hi : i < trP.length := by
    have h' := h
    rw [Trace.at?_eq_some_iff] at h'
    obtain ⟨hlt, -⟩ := h'
    rwa [Trace.length_erase] at hlt
  have := Trace.invariant_at trP i hi hinv
  suffices Trace.Invariant.Part.Invariant (trP.prefix i) (PersistentGlobalState.State.TracePart.Exec.mk f) by
    simp_all [Trace.Invariant.Part.Invariant]
  rewrite [← Trace.Invariant.Has.invariant_commutes]
  simp [Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase] at h
  grind

/-! ## Terms -/

theorem hpair (a b : Bytes) : app sig "pair" [a, b] = node "pair" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpk (a : Bytes) : app sig "pk" [a] = node "pk" [a] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem haenc (a b : Bytes) : app sig "aenc" [a, b] = node "aenc" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hmultp (a b : Bytes) : app sig "multp" [a, b] = node "multp" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hplus (a b : Bytes) : app sig "plus" [a, b] = node "plus" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hminus (a b : Bytes) : app sig "minus" [a, b] = node "minus" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hU (a b : Bytes) : app sig "U" [a, b] = node "U" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hsf (a b : Bytes) : app sig "s" [a, b] = node "s" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hMAC (a b : Bytes) : app sig "MAC" [a, b] = node "MAC" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hPRF (xs : List Bytes) : app sig "PRF" xs = node "PRF" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hH1 (xs : List Bytes) : app sig "H1" xs = node "H1" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hH2 (xs : List Bytes) : app sig "H2" xs = node "H2" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hH3 (xs : List Bytes) : app sig "H3" xs = node "H3" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hH4 (xs : List Bytes) : app sig "H4" xs = node "H4" xs := TamarinDyLean.app_of_freeSym sig (by decide) _

/-- A publishable node: its arguments are publishable. -/
theorem node_pub {tr : ProofTrace} {f : String} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false := by first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    (node f args).Publishable tr := node_publishable h hpriv

/-- `multp(a, b)` is invariant if `a` and `b` are. -/
theorem multp_inv {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (node "multp" [a, b]).Invariant tr := by
  refine (node_Invariant_kdf multp_role (by decide) _ _).2 ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- `multp(a, b)` of publishable values is publishable. -/
theorem multp_pub {tr : ProofTrace} {a b : Bytes} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (node "multp" [a, b]).Publishable tr := by
  refine node_pub ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- `multp(a, b)` of invariant values whose protocol part is corrupt is publishable. -/
theorem multp_pubL {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr)
    (hl : (multpL a b).IsCorrupt tr.erase) : (node "multp" [a, b]).Publishable tr :=
  ⟨multp_inv ha hb, by
    rw [node_label_kdf multp_role (by decide), kdf_multp]
    exact canFlow_of_corrupt (by rw [Label.isCorrupt_join]; exact .inl hl)⟩

/-- `s(a, b)` of invariant values is publishable (its protocol part is public). -/
theorem s_pub {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (node "s" [a, b]).Publishable tr := by
  refine ⟨(node_Invariant_kdf s_role (by decide) _ _).2 ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  · rw [node_label_kdf s_role (by decide), kdf_s]
    exact canFlow_of_corrupt (by rw [Label.isCorrupt_join]; exact .inl (Label.isCorrupt_pub _))

/-- A generic node (or a pair) is invariant if its arguments are. -/
theorem gen_inv {tr : ProofTrace} {f : String} {args : List Bytes} (hs : shape f args = .other)
    (h : ∀ a ∈ args, a.Invariant tr) : (node f args).Invariant tr :=
  (node_Invariant _ _ _).2 ⟨h, by rw [hs]; trivial⟩

/-- A generic node (or a pair) is corrupt if its arguments are. -/
theorem gen_corrupt {tr : ProofTrace} {trL : ExecTrace} {f : String} {args : List Bytes}
    (hs : shape f args = .other) (hd : f ∉ destructors) (hpk : f ≠ "pk")
    (h : ∀ a ∈ args, (a.label tr).IsCorrupt trL) : ((node f args).label tr).IsCorrupt trL := by
  rw [node_label]
  unfold labelRule
  simp only [hd, hpk, or_self, ↓reduceIte, hs]
  clear hs
  induction args with
  | nil => exact Label.isCorrupt_pub _
  | cons b bs ih =>
    simp only [List.foldr_cons, Label.isCorrupt_meet]
    exact ⟨h b (by simp), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩

theorem inv_of_pub {tr : ProofTrace} {x : Bytes} (h : x.Publishable tr) : x.Invariant tr := h.1

/-- A value with the public label is publishable. -/
theorem pub_of_label {tr : ProofTrace} {x : Bytes} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr := ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩

/-- A value with a corrupt label is publishable. -/
theorem pub_of_corrupt {tr : ProofTrace} {x : Bytes} (hi : x.Invariant tr) (hl : (x.label tr).IsCorrupt tr.erase) :
    x.Publishable tr := ⟨hi, canFlow_of_corrupt hl⟩

set_option hygiene false in
/-- Publishable and invariant terms built from publishable and invariant values (not hygienic, so that
    `rfl` in the `rcases` patterns substitutes). -/
macro "pubs" : tactic => `(tactic| repeat' (first
  | assumption
  | exact pub_publishable _ _
  | exact inv_of_pub (pub_publishable _ _)
  | exact inv_of_pub (by assumption)
  | exact hfrP _ _
  | exact inv_of_pub (hfrP _ _)
  | (refine pk_publishable ?_)
  | (refine multp_pub ?_ ?_)
  | (refine multp_inv ?_ ?_)
  | (refine s_pub ?_ ?_)
  | (refine (node_Invariant "pk" _ _).2 ⟨?_, trivial⟩; intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha)
  | (refine gen_inv rfl ?_; intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha;
     rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  | (refine node_pub ?_; intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha;
     rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)))

/-- The fresh values of a rule with public labels. -/
abbrev pubL {V : Type} : V → Nat → (Bytes → Label) × Usage := fun _ _ => (fun _ => Label.pub, Usage.nothing)

/-- The invariant of premise `k` of a rule step (by its position, so that the rule's terms are not
    restated). -/
theorem prem_at {ps : List (Prem Fact)} {tr : ProofTrace}
    (h : ∀ p ∈ ps, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) (k : Nat) (hk : k < ps.length) :
    PersistentGlobalState.GlobalStateInv.Invariant (ps[k]).fact tr := h _ (List.getElem_mem hk)

/-- An encryption of a publishable message under a public key is publishable. -/
theorem aenc_publishable_msg {tr : ProofTrace} {m k : Bytes} (hm : m.Publishable tr) (hk : k.Invariant tr) :
    (node "aenc" [m, node "pk" [k]]).Publishable tr :=
  aenc_publishable hm.1 hk (Bytes.wellFormed_of_invariant _ _ hk) (.inr hm)

/-- A node of two publishable values is publishable. -/
theorem node2_pub {tr : ProofTrace} {f : String} {a b : Bytes} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false := by first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    (node f [a, b]).Publishable tr := by
  refine node_pub ?_ hpriv
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- A pair of publishable values is publishable. -/
theorem pair2_pub {tr : ProofTrace} {a b : Bytes} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (node "pair" [a, b]).Publishable tr := by
  refine node_pub ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- The components of a publishable pair are publishable. -/
theorem pair_pub {tr : ProofTrace} {a b : Bytes} (h : (node "pair" [a, b]).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨node_args_publishable (by decide) rfl (by decide) h a (by simp),
   node_args_publishable (by decide) rfl (by decide) h b (by simp)⟩

/-- The components of a publishable generic node are publishable. -/
theorem gen_args_pub {tr : ProofTrace} {f : String} {args : List Bytes} (hs : shape f args = .other)
    (hd : f ∉ destructors := by decide) (hpk : f ≠ "pk" := by decide) (h : (node f args).Publishable tr) :
    ∀ a ∈ args, a.Publishable tr :=
  node_args_publishable hd hs hpk h

/-- The components of an invariant node are invariant. -/
theorem node_args_inv {tr : ProofTrace} {f : String} {args : List Bytes} (h : (node f args).Invariant tr) :
    ∀ a ∈ args, a.Invariant tr := ((node_Invariant f args tr).1 h).1

/-- A pair is no encryption. -/
theorem aenc_ne_pair {a b c d : Bytes} : node "aenc" [a, b] ≠ node "pair" [c, d] := fun h => by
  have := (node_inj h).1; exact absurd this (by decide)

/-- A message on the secure channel that is not tagged `'cre'` is publishable. -/
theorem chan_pub {tr : ProofTrace} {a x : Bytes} (h : chanInv a x tr) (hx : ∀ y, x ≠ node "pair" [pub "cre", y]) :
    x.Publishable tr := by
  rcases h.2 with ⟨hp, -⟩ | ⟨A, B, C, D, hy, -⟩
  · exact hp
  · exact absurd hy (hx _)

/-- A publishable message on the secure channel, not tagged `'cre'`. -/
theorem chan_of_pub {tr : ProofTrace} {a x : Bytes} (h : x.Publishable tr) (hx : ∀ y, x ≠ node "pair" [pub "cre", y]) :
    chanInv a x tr := ⟨h.1, .inl ⟨h, hx⟩⟩

theorem pub_label (s : String) (tr : ProofTrace) : (pub s).label tr = Label.pub := by
  rw [pub, Literal.literalToBytes.label]

theorem isFresh_pub (s : String) : isFresh (pub s) = false := by
  simp [isFresh, pub, bytes_disjoint.rnd_lit]

/-- Two tags differ. -/
theorem tag_ne {s t : String} (h : s ≠ t) {y z : Bytes} : node "pair" [pub s, y] ≠ node "pair" [pub t, z] := by
  intro he
  have := (node_inj he).2
  simp only [List.cons.injEq] at this
  exact h (pub_eq_pub.1 this.1)

/-! ## The rules keep the invariant -/

theorem chanOut_ok : RuleInv ChanOut_S pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_at hprems 0 (by simp [ChanOut_S])
  simp only [ChanOut_S, List.getElem_cons_zero, List.getElem_cons_succ] at h
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, ChanOut_S], fun tr' hle _ _ => ⟨?_, by simp [ChanOut_S]⟩⟩
  intro c hc
  simp only [ChanOut_S, List.mem_singleton] at hc
  subst hc
  exact chanInv_later hle h⟩

theorem chanIn_ok : RuleInv ChanIn_S pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_at hprems 0 (by simp [ChanIn_S])
  simp only [ChanIn_S, List.getElem_cons_zero, List.getElem_cons_succ] at h
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, ChanIn_S], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_S]⟩⟩
  intro c hc
  simp only [ChanIn_S, List.mem_singleton] at hc
  subst hc
  exact chanInv_later hle h⟩

/-- The trace has the `n` fresh values of a step before its event. -/
theorem len_of_fresh {tr : ProofTrace} {n : Nat} {x : Bytes} (hn : 0 < n) (hx : x.Invariant tr)
    (he : x = freshAt (tr.length - n + (n - 1))) : n ≤ tr.length := by
  rw [he] at hx
  have := freshAt_wellFormed (Bytes.wellFormed_of_invariant _ _ hx)
  omega

/-- The issuer's fresh values: `~isk` (the third) is the issuer's key. -/
def issuerL (I : Bytes) : Nat → (Bytes → Label) × Usage
  | 2 => (fun _ => iskL I, iskU I)
  | _ => (fun _ => Label.pub, Usage.nothing)

theorem issuer_setup_ok : RuleInvF ISSUER_SETUP (fun σ => issuerL σ.I) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, ISSUER_SETUP], fun tr' hle _ hlog => ?_⟩
  have hL : 4 ≤ tr.length := len_of_fresh (n := 4) (by decide) (hfr 3 (by decide)).1 (hpos 3 (by decide)).2
  have hK := lift3 hle (hfr 0 (by decide))
  have hP := lift3 hle (hfr 1 (by decide))
  have hI := lift3 hle (hfr 2 (by decide))
  have hB := lift3 hle (hfr 3 (by decide))
  simp only [issuerL] at hK hP hI hB
  have hK' := pub_of_label hK.1 hK.2.1
  have hP' := pub_of_label hP.1 hP.2.1
  have hB' := pub_of_label hB.1 hB.2.1
  have hIi := hI.1
  have hisk : iskInv σ.I fr[2] tr' := ⟨hI.1, hI.2.1, hI.2.2, tr.length - 4 + 2, (hpos 2 (by decide)).2, _,
    by rw [show tr.length - 4 + 2 + 2 = tr.length by omega]; exact hlog, rfl⟩
  refine ⟨?_, ?_⟩
  · rule_concs ISSUER_SETUP
    · exact hisk
    · exact ⟨_, rfl, hisk⟩
    · exact hK'
    · exact ⟨hP', (hpos 1 (by decide)).1⟩
    · exact hB'
  · intro o ho
    simp only [ISSUER_SETUP, ISSUER_SETUP.ipk, List.mem_singleton] at ho
    subst ho
    simp only [tuple, hpair, hH1, hpk]
    pubs⟩

theorem issuer_key_reveal_ok : RuleInv ISSUER_KEY_REVEAL pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_at hprems 0 (by simp [ISSUER_KEY_REVEAL])
  simp only [ISSUER_KEY_REVEAL, List.getElem_cons_zero, List.getElem_cons_succ] at h
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, ISSUER_KEY_REVEAL], fun tr' hle _ hlog => ⟨by simp [ISSUER_KEY_REVEAL], ?_⟩⟩
  obtain ⟨hi, hl, -⟩ := iskInv_later hle h
  intro o ho
  simp only [ISSUER_KEY_REVEAL, List.mem_singleton] at ho
  subst ho
  refine ⟨hi, ?_⟩
  rw [hl]
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.IssuerKeyReveal σ.I) (by simp [ISSUER_KEY_REVEAL])
  exact fun trL hL _ => ⟨j, actionAt_later hL hj⟩⟩

theorem platform_corrupt_ok : RuleInv PLATFORM_CORRUPT pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := prem_at hprems 0 (by simp [PLATFORM_CORRUPT])
  simp only [PLATFORM_CORRUPT, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  have h2 := prem_at hprems 1 (by simp [PLATFORM_CORRUPT])
  simp only [PLATFORM_CORRUPT, List.getElem_cons_zero, List.getElem_cons_succ] at h2
  simp only [Prem.fact, stateInv_user] at h1 h2
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, PLATFORM_CORRUPT], fun tr' hle _ hlog => ⟨by simp [PLATFORM_CORRUPT], ?_⟩⟩
  obtain ⟨hi, hl, -⟩ := lift3 hle h1
  obtain ⟨k, hk, hki⟩ := h2
  have hki' := (lift3 hle hki).1
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.RevealEK σ.PS) (by simp [PLATFORM_CORRUPT])
  have hsk : σ.sk_ek.Publishable tr' := ⟨hi, by
    rw [hl]
    exact fun trL hL _ => ⟨j, actionAt_later hL hj⟩⟩
  intro o ho
  simp only [PLATFORM_CORRUPT, List.mem_singleton] at ho
  subst ho
  rw [hk]
  simp only [tuple, hpair, hH1, hpk]
  pubs⟩

/-- A platform's `tsk` is invariant. -/
theorem tsk_inv {PS x : Bytes} {tr : ProofTrace} (h : tskInv PS x tr) : x.Invariant tr := by
  obtain ⟨seed, Ki, cnt, rfl, hi, -, hK, hc, -⟩ := h
  exact gen_inv rfl (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hi
    · exact hK.1
    · exact hc.1)

/-- A platform's `tsk` is `PRF(…)`. -/
theorem tsk_prf {PS x : Bytes} {tr : ProofTrace} (h : tskInv PS x tr) : ∃ a b c, x = node "PRF" [a, b, c] := by
  obtain ⟨seed, Ki, cnt, rfl, -⟩ := h
  exact ⟨_, _, _, rfl⟩

theorem reveal_tsk_ok : RuleInv REVEAL_TSK pubL := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := prem_at hprems 0 (by simp [REVEAL_TSK])
  simp only [REVEAL_TSK, List.getElem_cons_zero, List.getElem_cons_succ] at h
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, REVEAL_TSK], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rule_concs REVEAL_TSK
    trivial
  · obtain ⟨seed, Ki, cnt, hx, hi, hl, hK, hc, -⟩ := tskInv_later hle h
    obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.RevealTsk σ.PS) (by simp [REVEAL_TSK])
    have hs : seed.Publishable tr' := pub_of_corrupt hi (by rw [hl]; exact ⟨j, hj⟩)
    intro o ho
    simp only [REVEAL_TSK, List.mem_singleton] at ho
    subst ho
    have hPS : σ.PS.Publishable tr' := isPub_publishable hwf.1 _
    simp only [tuple, hpair, hH1, hx]
    pubs⟩

theorem platform_setup_ok : RuleInv PLATFORM_SETUP (fun σ _ => (fun _ => ekL σ.PS, ekU σ.PS)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, PLATFORM_SETUP], fun tr' hle _ _ => ?_⟩
  have hE := lift3 hle (hfr 0 (by decide))
  have hEi := hE.1
  refine ⟨?_, ?_⟩
  · rule_concs PLATFORM_SETUP
    · exact hE
    · exact ⟨_, rfl, hE⟩
    all_goals trivial
  · intro o ho
    simp only [PLATFORM_SETUP, PLATFORM_SETUP.pk_ek, List.mem_singleton] at ho
    subst ho
    simp only [hpk]
    pubs⟩

theorem issuer_join_one_ok : RuleInv ISSUER_JOIN_ONE pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 := prem_at hprems 0 (by simp [ISSUER_JOIN_ONE])
  simp only [ISSUER_JOIN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨k, hk, hki⟩ := h1
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, ISSUER_JOIN_ONE], fun tr' hle _ hlog => ?_⟩
  have hN := lift3 hle (hfr 0 (by decide))
  have hM := lift3 hle (hfr 1 (by decide))
  have hN' := pub_of_label hN.1 hN.2.1
  have hM' := pub_of_label hM.1 hM.2.1
  have hki' := lift3 hle hki
  refine ⟨?_, ?_⟩
  · rule_concs ISSUER_JOIN_ONE
    trivial
  · intro o ho
    simp only [ISSUER_JOIN_ONE, ISSUER_JOIN_ONE.msg, List.mem_singleton] at ho
    subst ho
    rw [hk]
    simp only [tuple, hpair, hH1, hpk, haenc]
    exact aenc_publishable_msg (by pubs) hki'.1⟩

theorem as_join_one_ok : RuleInv AS_JOIN_ONE pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_at hprems 0 (by simp [AS_JOIN_ONE])
  simp only [AS_JOIN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h
  simp only [Prem.fact, stateInv_In] at h
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, AS_JOIN_ONE], fun tr' hle _ _ => ⟨?_, by simp [AS_JOIN_ONE]⟩⟩
  have h' := Bytes.Publishable.mono_fast _ _ _ hle h
  rule_concs AS_JOIN_ONE
  exact chan_of_pub h' (fun y hy => by
    simp only [AS_JOIN_ONE.msg, haenc] at hy
    exact aenc_ne_pair hy)⟩

/-- The content `x` of a request `aenc(<'ISSUER_REQ', x>, pk(k))` that is publishable is publishable. -/
theorem req_pub {tr : ProofTrace} {x k : Bytes}
    (h : (node "aenc" [node "pair" [pub "ISSUER_REQ", x], node "pk" [k]]).Publishable tr) : x.Publishable tr := by
  obtain ⟨hmi, henc⟩ := aenc_inv h
  have hxi := node_args_inv hmi x (by simp)
  rcases henc with ⟨-, hp⟩ | hp
  · obtain ⟨hwf, hc⟩ := hp.1 x (by simp [tuple, hpair])
    exact ⟨hxi, hc⟩
  · exact (pair_pub hp).2

/-- The fresh values of `PS_JOIN_ONE`: `~DAASeed` (the first) is the platform's DAA seed. -/
def psJoinL (PS : Bytes) : Nat → (Bytes → Label) × (Bytes → Usage)
  | 0 => (fun _ => tskL PS, fun _ => Usage.nothing)
  | _ => (fun _ => Label.pub, fun _ => Usage.nothing)

theorem ps_join_one_ok : RuleInvP PS_JOIN_ONE (fun σ => psJoinL σ.PS) := ⟨by
  intro σ hs fr tr _ _ hfr hpos hlen hprems hst
  have hln : hs.length = 5 := by rw [hlen]; simp [PS_JOIN_ONE]
  match hs, hln, hlen, hst with
  | [u0, u1, u2, u3, u4], _, hlen, hst =>
  have h0 := prem_at hprems 0 (by simp [PS_JOIN_ONE])
  simp only [PS_JOIN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  have h1 := prem_at hprems 1 (by simp [PS_JOIN_ONE])
  simp only [PS_JOIN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  have h2 := prem_at hprems 2 (by simp [PS_JOIN_ONE])
  simp only [PS_JOIN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h2
  have h3 := prem_at hprems 3 (by simp [PS_JOIN_ONE])
  simp only [PS_JOIN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h3
  have h4 := prem_at hprems 4 (by simp [PS_JOIN_ONE])
  simp only [PS_JOIN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h4
  simp only [Prem.fact, stateInv_user] at h0 h1 h3 h4
  have hst1 := hst (Prem.persistent (LFact.user (Fact.F_IssuerKi σ.I σ.Ki)), u1) (by simp [PS_JOIN_ONE])
  have hst2 := hst (Prem.persistent (LFact.user (Fact.F_PSEk σ.PS σ.sk_ek)), u2) (by simp [PS_JOIN_ONE])
  have hst3 := hst (Prem.persistent (LFact.user (Fact.F_IssuerPK σ.I σ.ipk)), u3) (by simp [PS_JOIN_ONE])
  have hst4 := hst (Prem.persistent (LFact.user (Fact.F_IssuerGenerator σ.I σ.P1)), u4) (by simp [PS_JOIN_ONE])
  simp only [Prem.fact] at hst1 hst2 hst3 hst4
  have hpers : (mkInstance PS_JOIN_ONE.name (PS_JOIN_ONE.actions σ fr) (PS_JOIN_ONE.prems σ fr)
      [u0, u1, u2, u3, u4]).persistent = [u1, u2, u3, u4] := by
    simp [mkInstance, PS_JOIN_ONE, Prem.isLinear]
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, PS_JOIN_ONE], fun tr' hle _ hlog => ⟨?_, by simp [PS_JOIN_ONE]⟩⟩
  have hle' := Trace.erase.mono _ _ hle
  have hL : 3 ≤ tr.length := len_of_fresh (n := 3) (by decide) (hfr 2 (by decide)).1 (hpos 2 (by decide)).2
  have hD := hfr 0 (by decide)
  have hC := hfr 1 (by decide)
  have hU := hfr 2 (by decide)
  simp only [psJoinL] at hD hC hU
  have hDi := Bytes.Invariant.mono_fast _ _ _ hle hD.1
  have hDl : fr[0].label tr' = tskL σ.PS := by
    rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hD.1)]; exact hD.2.1
  have hC' := Bytes.Publishable.mono_fast _ _ _ hle (pub_of_label hC.1 hC.2.1)
  have hU' := Bytes.Publishable.mono_fast _ _ _ hle (pub_of_label hU.1 hU.2.1)
  have hskI := (ekInv_later hle (show ekInv σ.PS σ.sk_ek tr from h2)).1
  have hKi := Bytes.Publishable.mono_fast _ _ _ hle h1
  have hP1 := Bytes.Publishable.mono_fast _ _ _ hle h4.1
  obtain ⟨k, hk, hki⟩ := h3
  have hki' := (iskInv_later hle hki).1
  -- the request's content is publishable
  have hmsg := chan_pub h0 (by
    intro y hy
    simp only [PS_JOIN_ONE.msg, PS_JOIN_ONE.pk_ek, tuple, hpair, hH1, hpk, haenc] at hy
    exact aenc_ne_pair hy)
  simp only [PS_JOIN_ONE.msg, PS_JOIN_ONE.pk_ek, tuple, hpair, hH1, hpk, haenc] at hmsg
  obtain ⟨hkm, hni⟩ := pair_pub (req_pub hmsg)
  have hkm' := Bytes.Publishable.mono_fast _ _ _ hle hkm
  have hni' := Bytes.Publishable.mono_fast _ _ _ hle hni
  have hipk : σ.ipk.Publishable tr' := by rw [hk, hpk]; exact pk_publishable hki'
  -- the seed was generated three positions before the event, which read `!F_PSEk(PS, sk_ek)`
  have hseed : fr[0] = freshAt (tr.length - 3) := by
    have := (hpos 0 (by decide)).2
    simp only [show PS_JOIN_ONE.nFresh = 3 from rfl, Nat.add_zero] at this
    exact this
  have hlog' : tr'.erase.EventLoggedAt (mkInstance PS_JOIN_ONE.name (PS_JOIN_ONE.actions σ fr)
      (PS_JOIN_ONE.prems σ fr) [u0, u1, u2, u3, u4]) (tr.length - 3 + 3) := by
    rw [show tr.length - 3 + 3 = tr.length by omega]; exact hlog
  have hSeed : SeedOf tr'.erase σ.sk_ek fr[0] :=
    ⟨_, hseed, _, hlog', rfl, u2, by rw [hpers]; simp, σ.PS, at_later hle' hst2⟩
  have htsk : tskInv σ.PS (node "PRF" [PS_JOIN_ONE.DAASeed fr, σ.Ki, PS_JOIN_ONE.cnt fr]) tr' := by
    refine ⟨fr[0], σ.Ki, fr[1], rfl, hDi, hDl, hKi, hC', _, hseed, _, hlog', rfl, ?_⟩
    rw [hpers]
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact ⟨_, at_later hle' hst1, fun PS' k' he => by cases he⟩
    · exact ⟨_, at_later hle' hst2, fun PS' k' he => by cases he; rfl⟩
    · exact ⟨_, at_later hle' hst3, fun PS' k' he => by cases he⟩
    · exact ⟨_, at_later hle' hst4, fun PS' k' he => by cases he⟩
  have htski := tsk_inv htsk
  -- `Q2 = multp(P1, tsk)`, `v = H2(pk(sk_ek), P1, Q2, U(u, P1), ipk, ni)` and `w = plus(u, multp(v, tsk))`
  have hQ2 : (node "multp" [σ.P1, node "PRF" [PS_JOIN_ONE.DAASeed fr, σ.Ki, PS_JOIN_ONE.cnt fr]]).Publishable tr' :=
    multp_pubL hP1.1 htski (.inr (.inl ⟨h4.2, tsk_prf htsk⟩))
  have hv : (node "H2" [node "pk" [σ.sk_ek], σ.P1,
      node "multp" [σ.P1, node "PRF" [PS_JOIN_ONE.DAASeed fr, σ.Ki, PS_JOIN_ONE.cnt fr]],
      node "U" [PS_JOIN_ONE.u fr, σ.P1], σ.ipk, σ.ni]).Publishable tr' := by
    pubs
  have hvt : (node "multp" [node "H2" [node "pk" [σ.sk_ek], σ.P1,
      node "multp" [σ.P1, node "PRF" [PS_JOIN_ONE.DAASeed fr, σ.Ki, PS_JOIN_ONE.cnt fr]],
      node "U" [PS_JOIN_ONE.u fr, σ.P1], σ.ipk, σ.ni],
      node "PRF" [PS_JOIN_ONE.DAASeed fr, σ.Ki, PS_JOIN_ONE.cnt fr]]).Publishable tr' :=
    multp_pubL hv.1 htski (.inr (.inr (.inr (.inl ⟨σ.sk_ek, _, fr[0], σ.Ki, fr[1], rfl, rfl, hSeed⟩))))
  have hw := node2_pub (f := "plus") hU' hvt
  have hg := node2_pub (f := "MAC") (pair2_pub (pub_publishable "gamma" _) (pair2_pub hP1 (pair2_pub hQ2 (pair2_pub hv hw))))
    hkm'
  rule_concs PS_JOIN_ONE
  · simp only [PS_JOIN_ONE.Q2, PS_JOIN_ONE.v, PS_JOIN_ONE.w, PS_JOIN_ONE.gamma, PS_JOIN_ONE.tsk, PS_JOIN_ONE.U,
      PS_JOIN_ONE.pk_ek, tuple, hpair, hH1, hmultp, hplus, hU, hH2, hpk, hMAC, hPRF]
    exact chan_of_pub (pair2_pub (pub_publishable "PS_RESP_OUT" _) (pair2_pub hQ2 (pair2_pub hv (pair2_pub hw hg))))
      (fun y hy => tag_ne (by decide) hy)
  · trivial
  · trivial
  · simp only [PS_JOIN_ONE.tsk, hPRF]
    exact htsk⟩

theorem as_join_two_ok : RuleInv AS_JOIN_TWO pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [AS_JOIN_TWO])
  simp only [AS_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  simp only [Prem.fact, stateInv_user] at h0
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, AS_JOIN_TWO], fun tr' hle _ _ => ⟨by simp [AS_JOIN_TWO], ?_⟩⟩
  have hm := chan_pub h0 (by
    intro y hy
    simp only [tuple, hpair, hH1] at hy
    exact tag_ne (by decide) hy)
  simp only [tuple, hpair, hH1] at hm
  obtain ⟨-, hm⟩ := pair_pub (Bytes.Publishable.mono_fast _ _ _ hle hm)
  obtain ⟨hQ2, hm⟩ := pair_pub hm
  obtain ⟨hv, hm⟩ := pair_pub hm
  obtain ⟨hw, hg⟩ := pair_pub hm
  intro o ho
  simp only [AS_JOIN_TWO, List.mem_singleton] at ho
  subst ho
  simp only [tuple, hpair, hH1]
  pubs⟩

/-! ### The issuer's check and the credential check -/

/-- `a` occurs in `b` (or is `b`). -/
inductive Occ : Bytes → Bytes → Prop
  | refl (a : Bytes) : Occ a a
  | arg {a y : Bytes} {f : String} {args : List Bytes} : Occ a y → y ∈ args → Occ a (node f args)

theorem Occ.trans {a b c : Bytes} (h1 : Occ a b) (h2 : Occ b c) : Occ a c := by
  induction h2 with
  | refl => exact h1
  | arg _ hy ih => exact .arg ih hy

/-- **No value occurs in its own arguments** (an occurs check, by induction on values). -/
theorem no_cycle : ∀ (b : Bytes) {f : String} {args : List Bytes} {y : Bytes},
    b = node f args → y ∈ args → Occ b y → False := by
  apply app_induction (fun b => ∀ {f : String} {args : List Bytes} {y : Bytes}, b = node f args → y ∈ args → Occ b y → False)
  · intro b hv f args y hb
    rw [hb, view_node] at hv
    cases hv
  · intro v ih f args y hb hy hocc
    have hn : BytesView.pack v = node v.sym v.args := rfl
    rw [hn] at hb hocc
    obtain ⟨rfl, rfl⟩ := node_inj hb
    cases hocc with
    | refl => exact ih _ hy rfl hy (.refl _)
    | arg h hy' => exact ih _ hy rfl hy' (Occ.trans (.arg (.refl _) hy) h)

/-- `app` builds a node, unless an equation rewrites at the root. -/
theorem app_cases (f : String) (args : List Bytes) :
    (Tamarin.app sig f args = node f args ∧ ∀ r ∈ sig.rules, r.rewrite? f args = none) ∨
      ∃ r ∈ sig.rules, r.rewrite? f args = some (Tamarin.app sig f args) := by
  unfold Tamarin.app
  have h1 : sig.multiset = false := rfl
  have h2 : sig.dh = false := rfl
  have h4 : sig.xor = false := rfl
  simp only [h1, h2, h4, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => exact .inl ⟨by simp [Semantics.Signature.acSym?, show sig.ac = [] from rfl], List.findSome?_eq_none_iff.1 hfs⟩
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact .inr ⟨r, hr, hrw⟩

/-- An equation with root `g` has the left-hand side `L`. -/
def rootIs (g : String) (L : Semantics.EquationTerm) (rr : Semantics.RRule) : Bool :=
  match rr.lhs with
  | .app h _ => h != g || Semantics.EquationTerm.beq rr.lhs L
  | .var _ => true

theorem lhs_of_root {g : String} {L : Semantics.EquationTerm} (hc : sig.rules.all (rootIs g L) = true) {rr : Semantics.RRule}
    (hr : rr ∈ sig.rules) {args : List Bytes} {b : Bytes} (hrw : rr.rewrite? g args = some b) : rr.lhs = L := by
  have h := List.all_eq_true.1 hc rr hr
  rcases rr with ⟨lhs, rhs⟩
  cases lhs using Semantics.EquationTerm.cases with
  | var n => simp [Semantics.RRule.rewrite?] at hrw
  | app h ps =>
    have hg := (rewrite_sound hrw).1
    subst hg
    simp only [rootIs, bne_self_eq_false, Bool.false_or] at h
    exact Semantics.EquationTerm.eq_of_beq h

def prfP : Semantics.EquationTerm := .app "PRF" [.var 3, .var 4, .var 5]
def h2P : Semantics.EquationTerm := .app "H2" [.app "pk" [.var 1], .var 2, .app "multp" [.var 2, prfP], .app "U" [.var 0, .var 2],
  .app "pk" [.var 6], .var 7]
/-- The left-hand side of the equation of `calcU`. -/
def calcUL : Semantics.EquationTerm := .app "calcU" [.app "minus" [.app "multp" [.app "plus" [.var 0, .app "multp" [h2P, prfP]], .var 2],
  .app "multp" [h2P, .app "multp" [.var 2, prfP]]]]

theorem calcU_root : sig.rules.all (rootIs "calcU" calcUL) = true := by decide

/-- **The issuer's check** `v = H2(pk_ek, P1, Q2, calcU(minus(multp(w, P1), multp(v, Q2))), ipk, ni)` holds only
    if `calcU` rewrites (otherwise `v` would occur in itself): then `Q2 = multp(P1, tsk)` and
    `w = plus(u, multp(v, tsk))`. -/
theorem issuer_check {pk_ek P1 Q2 w v ipk ni : Bytes}
    (h : v = node "H2" [pk_ek, P1, Q2, app sig "calcU" [node "minus" [node "multp" [w, P1], node "multp" [v, Q2]]],
      ipk, ni]) :
    ∃ tsk u, Q2 = node "multp" [P1, tsk] ∧ w = node "plus" [u, node "multp" [v, tsk]] := by
  rcases app_cases "calcU" [node "minus" [node "multp" [w, P1], node "multp" [v, Q2]]] with ⟨he, -⟩ | ⟨rr, hr, hrw⟩
  · rw [he] at h
    have hocc : Occ v (node "calcU" [node "minus" [node "multp" [w, P1], node "multp" [v, Q2]]]) :=
      .arg (y := node "minus" [node "multp" [w, P1], node "multp" [v, Q2]])
        (.arg (y := node "multp" [v, Q2]) (.arg (y := v) (.refl v) (by simp)) (by simp)) (by simp)
    exact (no_cycle v (y := node "calcU" [node "minus" [node "multp" [w, P1], node "multp" [v, Q2]]]) h
      (by simp) hocc).elim
  · have hl := lhs_of_root calcU_root hr hrw
    rcases rr with ⟨lhs, rhs⟩
    simp only at hl
    subst hl
    obtain ⟨-, s, hargs, -⟩ := rewrite_sound hrw
    simp only [calcUL, h2P, prfP, instEquationTerms, instEquationTerm, List.cons.injEq, node_eq_node, and_true, true_and] at hargs
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hargs
    exact ⟨_, _, rfl, rfl⟩

theorem haccept : accept() = node "accept" [] := TamarinDyLean.app_of_freeSym sig (by decide) _

/-- The left-hand side of the equation of `verifyCre`. -/
def verifyCreL : Semantics.EquationTerm := .app "verifyCre"
  [.app "multp" [.var 0, .var 1],
   .app "multp" [.var 2, .app "multp" [.var 0, .var 1]],
   .app "plus" [.app "multp" [.var 2, .app "multp" [.var 0, .var 1]],
     .app "multp" [.app "multp" [.var 0, .var 2], .app "multp" [.var 1, .app "PRF" [.var 3, .var 4, .var 5]]]],
   .app "multp" [.app "PRF" [.var 3, .var 4, .var 5], .app "multp" [.var 2, .app "multp" [.var 0, .var 1]]],
   .app "pk" [.var 2]]

theorem verifyCre_root : sig.rules.all (rootIs "verifyCre" verifyCreL) = true := by decide

/-- **A passed credential check** `verifyCre(A, B, C, D, ipk) = accept`: `A = multp(cr, P1)`, `B = multp(isk, A)`,
    `C = plus(B, multp(multp(cr, isk), multp(P1, tsk)))`, `D = multp(tsk, B)` and `ipk = pk(isk)`. -/
theorem verifyCre_accept {a1 a2 a3 a4 a5 : Bytes} (h : verifyCre(a1, a2, a3, a4, a5) = accept()) :
    ∃ cr P1 isk tsk, a1 = node "multp" [cr, P1] ∧ a2 = node "multp" [isk, a1] ∧
      a3 = node "plus" [a2, node "multp" [node "multp" [cr, isk], node "multp" [P1, tsk]]] ∧
      a4 = node "multp" [tsk, a2] ∧ a5 = node "pk" [isk] := by
  rw [haccept] at h
  rcases app_cases "verifyCre" [a1, a2, a3, a4, a5] with ⟨he, -⟩ | ⟨rr, hr, hrw⟩
  · rw [he] at h; exact absurd (node_inj h).1 (by decide)
  · have hl := lhs_of_root verifyCre_root hr hrw
    rcases rr with ⟨lhs, rhs⟩
    simp only at hl
    subst hl
    obtain ⟨-, s, hargs, -⟩ := rewrite_sound hrw
    simp only [verifyCreL, instEquationTerms, instEquationTerm, List.cons.injEq] at hargs
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hargs
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The credential -/

/-- `multp(a, b)` is corrupt if `a` and `b` are. -/
theorem multp_corrupt_args {tr : ProofTrace} {trL : ExecTrace} {a b : Bytes} (ha : (a.label tr).IsCorrupt trL)
    (hb : (b.label tr).IsCorrupt trL) : ((node "multp" [a, b]).label tr).IsCorrupt trL := by
  rw [node_label_kdf multp_role (by decide), Label.isCorrupt_join]
  exact .inr (by simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet]; exact ⟨ha, hb, Label.isCorrupt_pub _⟩)

/-- `multp(a, b)` is corrupt if its protocol part is. -/
theorem multp_corrupt_L {tr : ProofTrace} {trL : ExecTrace} {a b : Bytes} (h : (multpL a b).IsCorrupt trL) :
    ((node "multp" [a, b]).label tr).IsCorrupt trL := by
  rw [node_label_kdf multp_role (by decide), Label.isCorrupt_join, kdf_multp]
  exact .inl h

/-- The issuer's key is a fresh value. -/
theorem isk_fresh {I k : Bytes} {tr : ProofTrace} (h : iskInv I k tr) : isFresh k = true := by
  obtain ⟨-, -, -, p, rfl, -⟩ := h
  exact isFresh_freshAt p

/-- **The issuer's credential** `aenc(<'creI', <A, B, C>>, pk(k))` with `A = multp(cr, P1)`, `B = multp(isk, A)`
    and `C = plus(B, multp(multp(cr, isk), Q2))`, under the endorsement key `k` of `PS`, is publishable once
    `Running(PS, I, <'creI', A, B, C>)` is logged: it is honest if `k` has its usage; its parts `B` and `C` are
    corrupt once `RevealEK(PS)` is logged (`multpL`). -/
theorem cred_pub {tr : ProofTrace} {I PS k cr P1 isk Q2 : Bytes}
    (hek : ekInv PS k tr) (hisk : iskInv I isk tr) (hcr : cr.Invariant tr ∧ cr.label tr = Label.pub)
    (hcrF : isFresh cr = true) (hP1 : P1.Publishable tr) (hQ2 : Q2.Publishable tr)
    (hR : ∃ j, ActionAt tr.erase j (LAction.user (Action.Running PS I
      (creI (node "multp" [cr, P1]) (node "multp" [isk, node "multp" [cr, P1]])
        (node "plus" [node "multp" [isk, node "multp" [cr, P1]], node "multp" [node "multp" [cr, isk], Q2]]))))) :
    (node "aenc" [creI (node "multp" [cr, P1]) (node "multp" [isk, node "multp" [cr, P1]])
        (node "plus" [node "multp" [isk, node "multp" [cr, P1]], node "multp" [node "multp" [cr, isk], Q2]]),
      node "pk" [k]]).Publishable tr := by
  obtain ⟨jR, hjR⟩ := hR
  have hcr' := pub_of_label hcr.1 hcr.2
  have hiskI := hisk.1
  have hmi : (creI (node "multp" [cr, P1]) (node "multp" [isk, node "multp" [cr, P1]])
      (node "plus" [node "multp" [isk, node "multp" [cr, P1]], node "multp" [node "multp" [cr, isk], Q2]])).Invariant tr := by
    unfold creI
    pubs
  -- the credential is corrupt once `RevealEK(PS)` is logged
  have hmc : ∀ trL : ExecTrace, tr.erase ≤ trL → (ekL PS).IsCorrupt trL →
      ((creI (node "multp" [cr, P1]) (node "multp" [isk, node "multp" [cr, P1]])
        (node "plus" [node "multp" [isk, node "multp" [cr, P1]], node "multp" [node "multp" [cr, isk], Q2]])).label tr).IsCorrupt trL := by
    intro trL hL ⟨r, hr⟩
    have hA : ((node "multp" [cr, P1]).label tr).IsCorrupt trL :=
      multp_corrupt_args (by rw [hcr.2]; exact Label.isCorrupt_pub _) ((Label.isCorrupt_mono _ _ _ hL (corrupt_of_canFlow hP1.2)))
    have hB : ((node "multp" [isk, node "multp" [cr, P1]]).label tr).IsCorrupt trL :=
      multp_corrupt_L (.inr (.inr (.inr (.inr (.inl ⟨isk_fresh hisk, PS, I, _, jR, r, actionAt_later hL hjR, hr⟩)))))
    have hX : ((node "multp" [node "multp" [cr, isk], Q2]).label tr).IsCorrupt trL :=
      multp_corrupt_L (.inr (.inr (.inr (.inr (.inr ⟨⟨_, _, rfl⟩, PS, I, _, _, jR, r, actionAt_later hL hjR, hr⟩)))))
    unfold creI
    refine gen_corrupt rfl (by decide) (by decide) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [pub_label]; exact Label.isCorrupt_pub _
    refine gen_corrupt rfl (by decide) (by decide) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hA
    refine gen_corrupt rfl (by decide) (by decide) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hB
    refine gen_corrupt rfl (by decide) (by decide) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hB
    · exact hX
  have hwf := Bytes.wellFormed_of_invariant _ _ hek.1
  rcases hek.2.2 with hu | hkc
  · -- under the platform's endorsement key: honest
    refine aenc_publishable hmi hek.1 hwf (.inl ⟨?_, ?_, ?_⟩)
    · rw [hek.2.1]
      intro trL hL hc
      exact hmc trL hL hc
    · intro x hx
      simp only [creI, tuple, hpair, hH1] at hx
      exact absurd hx (tag_ne (by decide))
    · intro PS' hu' cre hcre
      rw [hu] at hu'
      obtain rfl := ekU_inj hu'
      simp only [creI, tuple, hpair, hH1, node_eq_node, List.cons.injEq, true_and, and_true] at hcre
      subst hcre
      exact ⟨I, isk, cr, P1, Q2, Bytes.wellFormed_of_invariant _ _ hisk.1, hisk.2.2.1, hisk.2.1, hcrF, rfl,
        jR, by simpa [creI, tuple, hpair] using hjR⟩
  · -- a revealed endorsement key: the credential is publishable
    refine aenc_publishable hmi hek.1 hwf (.inr ⟨hmi, ?_⟩)
    have hc := corrupt_of_canFlow hkc
    rw [hek.2.1] at hc
    exact canFlow_of_corrupt (hmc _ (Trace.le_refl _) hc)

theorem issuer_join_two_ok : RuleInvF ISSUER_JOIN_TWO pubL := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have h0 := prem_at hprems 0 (by simp [ISSUER_JOIN_TWO])
  simp only [ISSUER_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  have h2 := prem_at hprems 2 (by simp [ISSUER_JOIN_TWO])
  simp only [ISSUER_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h2
  have h4 := prem_at hprems 4 (by simp [ISSUER_JOIN_TWO])
  simp only [ISSUER_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h4
  have h5 := prem_at hprems 5 (by simp [ISSUER_JOIN_TWO])
  simp only [ISSUER_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h5
  simp only [Prem.fact, stateInv_user, stateInv_In] at h0 h2 h4 h5
  have hL : 1 ≤ tr.length := len_of_fresh (n := 1) (by decide) (hfr 0 (by decide)).1 (hpos 0 (by decide)).2
  have hcrE : fr[0] = freshAt (tr.length - 1) := by
    have := (hpos 0 (by decide)).2
    simp only [show ISSUER_JOIN_TWO.nFresh = 1 from rfl, Nat.add_zero] at this
    exact this
  obtain ⟨k, hk, hek⟩ := h5
  simp only [tuple, hpair, hH1] at h0
  obtain ⟨-, hm0⟩ := pair_pub h0
  obtain ⟨hQ2, hm0⟩ := pair_pub hm0
  obtain ⟨hv, hm0⟩ := pair_pub hm0
  obtain ⟨hw, -⟩ := pair_pub hm0
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [ISSUER_JOIN_TWO], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ISSUER_JOIN_TWO, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨hL, fr[0], σ.P1, σ.isk, σ.Q2, hcrE, ?_, h2, ?_, ?_⟩
    · simp only [creI, tuple, hpair, hH1, hmultp, hplus, ISSUER_JOIN_TWO.A, ISSUER_JOIN_TWO.B, ISSUER_JOIN_TWO.C,
        ISSUER_JOIN_TWO.creRandom] <;> rfl
    · intro PS' I' n' hm
      simp only [ISSUER_JOIN_TWO, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        LAction.user.injEq, reduceCtorEq, false_or, or_false, Action.Running.injEq] at hm
      exact ⟨hm.1, hm.2.1, hm.2.2⟩
    · intro heq
      have hve := heq σ.v (app sig "H2" [σ.pk_ek, σ.P1, σ.Q2, app sig "calcU" [app sig "minus"
        [app sig "multp" [σ.w, σ.P1], app sig "multp" [σ.v, σ.Q2]]], σ.ipk, σ.ni]) (by simp [ISSUER_JOIN_TWO])
      simp only [ISSUER_JOIN_TWO.vPrime, ISSUER_JOIN_TWO.UPrime, ISSUER_JOIN_TWO.wP1, ISSUER_JOIN_TWO.vQ2, hH2, hminus,
        hmultp] at hve
      obtain ⟨tsk, u, hQ, hwE⟩ := issuer_check hve
      refine ⟨tsk, k, [σ.P1, σ.Q2, app sig "calcU" [node "minus" [node "multp" [σ.w, σ.P1], node "multp" [σ.v, σ.Q2]]],
        σ.ipk, σ.ni], hQ, ?_, hek⟩
      rw [hwE] at hw
      have := (gen_args_pub rfl (by decide) (by decide) hw) (node "multp" [σ.v, tsk]) (by simp)
      rw [hve, hk, hpk] at this
      exact this
  · have hact := actionAt_of_loggedAt hlog (a := Action.Running σ.PS σ.I
      ⟪pub "creI", app sig "multp" [ISSUER_JOIN_TWO.creRandom fr, σ.P1],
        app sig "multp" [σ.isk, app sig "multp" [ISSUER_JOIN_TWO.creRandom fr, σ.P1]],
        app sig "plus" [app sig "multp" [σ.isk, app sig "multp" [ISSUER_JOIN_TWO.creRandom fr, σ.P1]],
          app sig "multp" [app sig "multp" [ISSUER_JOIN_TWO.creRandom fr, σ.isk], σ.Q2]]⟫) (by simp [ISSUER_JOIN_TWO])
    simp only [ISSUER_JOIN_TWO.A, ISSUER_JOIN_TWO.B, ISSUER_JOIN_TWO.C, ISSUER_JOIN_TWO.creRandom,
      tuple, hpair, hH1, hmultp, hplus] at hact
    have hCr := lift3 hle (hfr 0 (by decide))
    have hP1 := Bytes.Publishable.mono_fast _ _ _ hle h4.1
    intro o ho
    simp only [ISSUER_JOIN_TWO, List.mem_singleton] at ho
    subst ho
    rw [hk]
    simp only [ISSUER_JOIN_TWO.cre, ISSUER_JOIN_TWO.A, ISSUER_JOIN_TWO.B, ISSUER_JOIN_TWO.C, ISSUER_JOIN_TWO.creRandom,
      tuple, hpair, hH1, hmultp, hplus, hpk, haenc]
    have := cred_pub (ekInv_later hle hek) (iskInv_later hle h2) ⟨hCr.1, hCr.2.1⟩ (by rw [hcrE]; exact isFresh_freshAt _)
      hP1 (Bytes.Publishable.mono_fast _ _ _ hle hQ2) ⟨_, hact⟩
    exact this⟩

theorem as_join_three_ok : RuleInv AS_JOIN_THREE pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_at hprems 0 (by simp [AS_JOIN_THREE])
  simp only [AS_JOIN_THREE, List.getElem_cons_zero] at h
  simp only [Prem.fact, stateInv_In] at h
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, AS_JOIN_THREE], fun tr' hle _ _ => ⟨?_, by simp [AS_JOIN_THREE]⟩⟩
  have h' := Bytes.Publishable.mono_fast _ _ _ hle h
  rule_concs AS_JOIN_THREE
  exact chan_of_pub h' (fun y hy => by
    simp only [haenc] at hy
    exact aenc_ne_pair hy)⟩

theorem ps_join_two_ok : RuleInv PS_JOIN_TWO pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [PS_JOIN_TWO])
  simp only [PS_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  have h1 := prem_at hprems 1 (by simp [PS_JOIN_TWO])
  simp only [PS_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  have h2 := prem_at hprems 2 (by simp [PS_JOIN_TWO])
  simp only [PS_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h2
  simp only [Prem.fact, stateInv_user] at h0 h1 h2
  simp only [PS_JOIN_TWO.tsk, hPRF] at h2
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, PS_JOIN_TWO], fun tr' hle _ _ => ⟨?_, by simp [PS_JOIN_TWO]⟩⟩
  have hp := chan_pub h0 (by
    intro y hy
    simp only [PS_JOIN_TWO.creI, PS_JOIN_TWO.pk_ek, tuple, hpair, hH1, hpk, haenc] at hy
    exact aenc_ne_pair hy)
  have hp' := Bytes.Publishable.mono_fast _ _ _ hle hp
  have hek := ekInv_later hle h1
  have ht := tskInv_later hle h2
  have hi := hp'.1
  simp only [PS_JOIN_TWO.creI, PS_JOIN_TWO.pk_ek, tuple, hpair, hH1, hpk, haenc] at hi hp'
  have hm := node_args_inv hi (node "pair" [pub "creI", node "pair" [σ.A, node "pair" [σ.B, σ.C]]]) (by simp)
  have hcre := node_args_inv hm (node "pair" [σ.A, node "pair" [σ.B, σ.C]]) (by simp)
  have hA := node_args_inv hcre σ.A (by simp)
  have hBC := node_args_inv hcre (node "pair" [σ.B, σ.C]) (by simp)
  have hB := node_args_inv hBC σ.B (by simp)
  have hC := node_args_inv hBC σ.C (by simp)
  have htI := tsk_inv ht
  rule_concs PS_JOIN_TWO
  simp only [PS_JOIN_TWO.cre, PS_JOIN_TWO.D, PS_JOIN_TWO.tsk, tuple, hpair, hH1, hmultp, hPRF]
  refine ⟨?_, .inr ⟨σ.A, σ.B, σ.C, _, rfl, σ.sk_ek, _, hek, ht, rfl, hp'⟩⟩
  pubs⟩

/-- **The AS's credential check** (`AS_JOIN_FOUR`): given the credential `<'cre', <A, B, C, D>>` that the AS
    received from `PS` and the issuer's public key, a passed check `verifyCre(A, B, C, D, ipk) = accept` gives
    `ComD`. -/
theorem four_data {tr : ProofTrace} {I PS A B C D ipk : Bytes}
    (h0 : chanInv PS (node "pair" [pub "cre", node "pair" [A, node "pair" [B, node "pair" [C, D]]]]) tr)
    (h1 : ∃ k, ipk = pk(k) ∧ iskInv I k tr) (hv : verifyCre(A, B, C, D, ipk) = accept()) : ComD I PS A B C tr := by
  obtain ⟨cr, P1, isk, tsk, rfl, rfl, rfl, rfl, hipk⟩ := verifyCre_accept hv
  obtain ⟨k, hk, hki⟩ := h1
  rw [hk, hpk] at hipk
  obtain rfl : k = isk := by simpa using (node_inj hipk).2
  rcases h0.2 with ⟨-, hn⟩ | ⟨A', B', C', D', hx, sk, tsk', hsk, ht, hD, haenc⟩
  · exact absurd rfl (hn _)
  simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hx
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
  simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hD
  subst hD
  refine ⟨k, cr, P1, _, rfl, rfl, rfl, hki, ht, ?_⟩
  -- the encrypted credential: the issuer's for `PS`, or `PS`'s key is revealed, or the attacker made it
  obtain ⟨hmi, henc⟩ := aenc_inv haenc
  rcases henc with ⟨hflow, hp⟩ | hmp
  · rcases hsk.2.2 with hu | hskc
    · have hp' : AppPreds.encPred (sk.usage tr) (creI (node "multp" [cr, P1]) (node "multp" [k, node "multp" [cr, P1]])
          (node "plus" [node "multp" [k, node "multp" [cr, P1]], node "multp" [node "multp" [cr, k],
            node "multp" [P1, tsk]]])) tr := hp
      obtain ⟨I', isk', cr', P1', Q2', -, hu', -, -, hcre, ⟨j, hj⟩⟩ :=
        hp'.2 PS hu (node "pair" [node "multp" [cr, P1], node "pair" [node "multp" [k, node "multp" [cr, P1]],
          node "plus" [node "multp" [k, node "multp" [cr, P1]], node "multp" [node "multp" [cr, k],
            node "multp" [P1, tsk]]]]]) (by simp [creI, tuple, hpair])
      simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hcre
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, -⟩, -⟩ := hcre
      rcases hu' with hu' | hc'
      · rcases hki.2.2.1 with hu2 | hc2
        · obtain rfl := iskU_inj (hu'.symm.trans hu2)
          exact .inl ⟨j, hj⟩
        · exact .inr (.inr (.inl (by rw [hki.2.1] at hc2; exact corrupt_of_canFlow hc2)))
      · exact .inr (.inr (.inl (by rw [hki.2.1] at hc'; exact corrupt_of_canFlow hc')))
    · exact .inr (.inl (by rw [hsk.2.1] at hskc; exact corrupt_of_canFlow hskc))
  · -- the attacker made the credential: its parts are publishable
    unfold creI at hmp
    obtain ⟨-, hmp⟩ := pair_pub hmp
    obtain ⟨hA, hmp⟩ := pair_pub hmp
    obtain ⟨hB, hC⟩ := pair_pub hmp
    exact .inr (.inr (.inr ⟨hA, hB, hC⟩))

/-- The credential that the AS stores: its fresh parts are publishable. -/
theorem four_cre {tr : ProofTrace} {PS A B C D : Bytes}
    (h0 : chanInv PS (node "pair" [pub "cre", node "pair" [A, node "pair" [B, node "pair" [C, D]]]]) tr) :
    ascreInv (node "pair" [A, node "pair" [B, node "pair" [C, D]]]) tr := by
  have hfr : ∀ z ∈ [A, B, C, D], isFresh z = true → z.Publishable tr := by
    rcases h0.2 with ⟨-, hn⟩ | ⟨A', B', C', D', hx, sk, tsk, hsk, ht, hD, haenc⟩
    · exact absurd rfl (hn _)
    simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    subst h1 h2 h3 h4
    obtain ⟨hmi, henc⟩ := aenc_inv haenc
    -- the message is publishable, or its parts are nodes
    have hcase : (creI A B C).Publishable tr ∨ (∃ f xs, A = node f xs) ∧ (∃ f xs, B = node f xs) ∧
        (∃ f xs, C = node f xs) := by
      rcases henc with ⟨hflow, hp⟩ | hmp
      · rcases hsk.2.2 with hu | hskc
        · have hp' : AppPreds.encPred (sk.usage tr) (creI A B C) tr := hp
          obtain ⟨I', isk', cr', P1', Q2', -, -, -, -, hcre, -⟩ :=
            hp'.2 PS hu (node "pair" [A, node "pair" [B, C]]) (by simp [creI, tuple, hpair])
          simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hcre
          obtain ⟨e1, e2, e3⟩ := hcre
          exact .inr ⟨⟨_, _, e1⟩, ⟨_, _, e2⟩, ⟨_, _, e3⟩⟩
        · exact .inl ⟨hmi, Label.canFlow_trans _ _ _ _ hflow hskc⟩
      · exact .inl hmp
    intro z hz hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hcase with hmp | ⟨⟨f1, x1, e1⟩, ⟨f2, x2, e2⟩, ⟨f3, x3, e3⟩⟩
    · unfold creI at hmp
      obtain ⟨-, hmp⟩ := pair_pub hmp
      obtain ⟨hA, hmp⟩ := pair_pub hmp
      obtain ⟨hB, hC⟩ := pair_pub hmp
      rcases hz with rfl | rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hC
      · rw [hD, isFresh_node] at hf; cases hf
    · rcases hz with rfl | rfl | rfl | rfl
      · rw [e1, isFresh_node] at hf; cases hf
      · rw [e2, isFresh_node] at hf; cases hf
      · rw [e3, isFresh_node] at hf; cases hf
      · rw [hD, isFresh_node] at hf; cases hf
  refine ⟨node_args_inv h0.1 _ (by simp), ?_⟩
  intro A2 B2 C2 D2 he
  simp only [node_eq_node, List.cons.injEq, true_and, and_true] at he
  obtain ⟨h1, h2, h3, h4⟩ := he
  rw [← h1, ← h2, ← h3, ← h4]
  exact hfr

theorem as_join_four_ok : RuleInv AS_JOIN_FOUR pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [AS_JOIN_FOUR])
  simp only [AS_JOIN_FOUR, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  have h1 := prem_at hprems 1 (by simp [AS_JOIN_FOUR])
  simp only [AS_JOIN_FOUR, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  simp only [Prem.fact, stateInv_user] at h0 h1
  simp only [AS_JOIN_FOUR.cre, tuple, hpair, hH1] at h0
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [AS_JOIN_FOUR]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [AS_JOIN_FOUR, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun heq => ⟨σ.A, σ.B, σ.C, by simp [creI, tuple, hpair, hH1],
        four_data h0 h1 (heq _ _ (by simp [AS_JOIN_FOUR]))⟩, by simp [AS_JOIN_FOUR], by simp [AS_JOIN_FOUR]⟩
    · refine ⟨fun heq => ⟨σ.A, σ.B, σ.C, by simp [tuple, hpair, hH1],
        four_data h0 h1 (heq _ _ (by simp [AS_JOIN_FOUR]))⟩, by simp [AS_JOIN_FOUR], by simp [AS_JOIN_FOUR]⟩
  · rule_concs AS_JOIN_FOUR
    simp only [AS_JOIN_FOUR.cre, tuple, hpair, hH1]
    have := four_cre (chanInv_later hle h0)
    exact this⟩

theorem verifier_sign_one_ok : RuleInv VERIFIER_SIGN_ONE pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, VERIFIER_SIGN_ONE], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs VERIFIER_SIGN_ONE
    trivial
  · have hN := lift3 hle (hfr 0 (by decide))
    have hM := lift3 hle (hfr 1 (by decide))
    have hN' := pub_of_label hN.1 hN.2.1
    have hM' := pub_of_label hM.1 hM.2.1
    intro o ho
    simp only [VERIFIER_SIGN_ONE, VERIFIER_SIGN_ONE.msg, List.mem_singleton] at ho
    subst ho
    simp only [tuple, hpair, hH1]
    pubs⟩

/-- A message `<~sid, …>` on the secure channel is publishable (`~sid` is no public name). -/
theorem sid_pub {tr : ProofTrace} {a sid y : Bytes} (hsid : isFresh sid = true) (h : chanInv a ⟪sid, y⟫ tr) :
    (node "pair" [sid, y]).Publishable tr := by
  have := chan_pub h (by
    intro z hz
    simp only [tuple, hpair, hH1, node_eq_node, List.cons.injEq] at hz
    rw [hz.2.1, isFresh_pub] at hsid
    cases hsid)
  simpa [tuple, hpair] using this

/-- A message `<~sid, …>` with a fresh `~sid` is not tagged `'cre'`. -/
theorem sid_ne_cre {sid x y : Bytes} (hsid : isFresh sid = true) : node "pair" [sid, x] ≠ node "pair" [pub "cre", y] := by
  intro he
  simp only [node_eq_node, List.cons.injEq] at he
  rw [he.2.1, isFresh_pub] at hsid
  cases hsid

theorem as_sign_one_ok : RuleInvP AS_SIGN_ONE (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos hlen hprems hst
  have hln : hs.length = 3 := by rw [hlen]; simp [AS_SIGN_ONE]
  match hs, hln, hlen, hst with
  | [u0, u1, u2], _, hlen, hst =>
  have h0 := prem_at hprems 0 (by simp [AS_SIGN_ONE])
  simp only [AS_SIGN_ONE, List.getElem_cons_zero] at h0
  have h1 := prem_at hprems 1 (by simp [AS_SIGN_ONE])
  simp only [AS_SIGN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  have h2 := prem_at hprems 2 (by simp [AS_SIGN_ONE])
  simp only [AS_SIGN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h2
  simp only [Prem.fact, stateInv_user, stateInv_In] at h0 h1 h2
  have hst2 := hst (Prem.persistent (LFact.user (Fact.F_ASCre σ.AS σ.PS ⟪σ.A, σ.B, σ.C, σ.D⟫)), u2)
    (by simp [AS_SIGN_ONE])
  simp only [Prem.fact, tuple, hpair, hH1] at hst2
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, AS_SIGN_ONE], fun tr' hle _ hlog => ⟨?_, by simp [AS_SIGN_ONE]⟩⟩
  have hle' := Trace.erase.mono _ _ hle
  have hL : 3 ≤ tr.length := len_of_fresh (n := 3) (by decide) (hfr 2 (by decide)).1 (hpos 2 (by decide)).2
  have hfrP : ∀ i (hi : i < AS_SIGN_ONE.nFresh), fr[i].Publishable tr' := fun i hi =>
    pub_of_label (lift3 hle (hfr i hi)).1 (lift3 hle (hfr i hi)).2.1
  have hlE : fr[1] = freshAt (tr.length - 3 + 1) := by
    have := (hpos 1 (by decide)).2
    simp only [show AS_SIGN_ONE.nFresh = 3 from rfl] at this
    exact this
  have hSign : SignRand tr'.erase fr[1] :=
    ⟨_, hlE, _, by rw [show tr.length - 3 + 1 + 2 = tr.length by omega]; exact hlog, rfl⟩
  have hPart : ∀ y ∈ [σ.A, σ.B, σ.C, σ.D], CredPart tr'.erase y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    exact ⟨σ.AS, σ.PS, σ.A, σ.B, σ.C, σ.D, ⟨u2, at_later hle' hst2⟩, hy⟩
  have hbsn := Bytes.Publishable.mono_fast _ _ _ hle h1
  have hm := Bytes.Publishable.mono_fast _ _ _ hle h0
  simp only [AS_SIGN_ONE.msg, tuple, hpair, hH1] at hm
  obtain ⟨-, hm⟩ := pair_pub hm
  obtain ⟨hnv, hmm⟩ := pair_pub hm
  have hc := Bytes.Invariant.mono_fast _ _ _ hle h2.1
  simp only [AS_SIGN_ONE.cre, tuple, hpair, hH1] at hc
  have hA := node_args_inv hc σ.A (by simp)
  have hc2 := node_args_inv hc (node "pair" [σ.B, node "pair" [σ.C, σ.D]]) (by simp)
  have hB := node_args_inv hc2 σ.B (by simp)
  have hc3 := node_args_inv hc2 (node "pair" [σ.C, σ.D]) (by simp)
  have hC := node_args_inv hc3 σ.C (by simp)
  have hD := node_args_inv hc3 σ.D (by simp)
  have hl := (hfrP 1 (by decide)).1
  have hR : (node "multp" [AS_SIGN_ONE.l fr, σ.A]).Publishable tr' :=
    multp_pubL hl hA (.inl ⟨hSign, hPart _ (by simp)⟩)
  have hS : (node "multp" [AS_SIGN_ONE.l fr, σ.B]).Publishable tr' :=
    multp_pubL hl hB (.inl ⟨hSign, hPart _ (by simp)⟩)
  have hT : (node "multp" [AS_SIGN_ONE.l fr, σ.C]).Publishable tr' :=
    multp_pubL hl hC (.inl ⟨hSign, hPart _ (by simp)⟩)
  have hW : (node "multp" [AS_SIGN_ONE.l fr, σ.D]).Publishable tr' :=
    multp_pubL hl hD (.inl ⟨hSign, hPart _ (by simp)⟩)
  have hsidF : isFresh (AS_SIGN_ONE.sid fr) = true := (hpos 2 (by decide)).1
  have hcc : (node "H3" [node "multp" [AS_SIGN_ONE.l fr, σ.A], node "multp" [AS_SIGN_ONE.l fr, σ.B],
      node "multp" [AS_SIGN_ONE.l fr, σ.C], node "multp" [AS_SIGN_ONE.l fr, σ.D], σ.nv]).Publishable tr' :=
    node_pub (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact hR
      · exact hS
      · exact hT
      · exact hW
      · exact hnv)
  rule_concs AS_SIGN_ONE
  · simp only [AS_SIGN_ONE.PSSign, AS_SIGN_ONE.c, AS_SIGN_ONE.R, AS_SIGN_ONE.S, AS_SIGN_ONE.T, AS_SIGN_ONE.W,
      tuple, hpair, hH1, hmultp, hH3]
    exact chan_of_pub (pair2_pub (hfrP 2 (by decide)) (pair2_pub (pub_publishable "PSSign" _) (pair2_pub hcc
      (pair2_pub (hfrP 0 (by decide)) (pair2_pub hS (pair2_pub hmm hbsn)))))) (fun y hy => sid_ne_cre hsidF hy)
  · simp only [AS_SIGN_ONE.R, AS_SIGN_ONE.S, AS_SIGN_ONE.T, AS_SIGN_ONE.W, hmultp]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hR
    · exact hS
    · exact hT
    · exact hW
    · exact hfrP 0 (by decide)
    · exact hnv
    · exact hmm⟩

theorem ps_sign_one_ok : RuleInv PS_SIGN_ONE pubL := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have h0 := prem_at hprems 0 (by simp [PS_SIGN_ONE])
  simp only [PS_SIGN_ONE, List.getElem_cons_zero] at h0
  have h3 := prem_at hprems 1 (by simp [PS_SIGN_ONE])
  simp only [PS_SIGN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h3
  simp only [Prem.fact, stateInv_user] at h0 h3
  simp only [PS_SIGN_ONE.tsk, hPRF] at h3
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, PS_SIGN_ONE], fun tr' hle _ _ => ⟨?_, by simp [PS_SIGN_ONE]⟩⟩
  have hsid : isFresh σ.sid = true := by simp only [PS_SIGN_ONE] at hwf; exact hwf.2.2.1
  have hJF : isFresh σ.J = true := by simp only [PS_SIGN_ONE] at hwf; exact hwf.2.2.2.2.2.2.2.2.1
  have hm := Bytes.Publishable.mono_fast _ _ _ hle (sid_pub hsid h0)
  have ht := tskInv_later hle h3
  have htI := tsk_inv ht
  have hN := lift3 hle (hfr 0 (by decide))
  have hR := lift3 hle (hfr 1 (by decide))
  have hN' := pub_of_label hN.1 hN.2.1
  have hR' := pub_of_label hR.1 hR.2.1
  simp only [PS_SIGN_ONE.PSSign, PS_SIGN_ONE.c, tuple, hpair, hH1, hH3] at hm
  obtain ⟨hsid', hm⟩ := pair_pub hm
  obtain ⟨-, hm⟩ := pair_pub hm
  obtain ⟨hc, hm⟩ := pair_pub hm
  obtain ⟨hJ, hm⟩ := pair_pub hm
  obtain ⟨hS, hm⟩ := pair_pub hm
  obtain ⟨hmm, hbsn⟩ := pair_pub hm
  have hK : (node "multp" [node "PRF" [σ.DAASeed, σ.Ki, σ.cnt], σ.J]).Publishable tr' :=
    multp_pubL htI hJ.1 (.inr (.inr (.inl ⟨tsk_prf ht, hJF⟩)))
  have hs' : (node "s" [PS_SIGN_ONE.randS1 fr, node "PRF" [σ.DAASeed, σ.Ki, σ.cnt]]).Publishable tr' :=
    s_pub hR'.1 htI
  have hc' : (node "H3" [σ.R, σ.S, σ.T, σ.W, σ.nv]).Publishable tr' := hc
  have hR1 : (node "multp" [PS_SIGN_ONE.randS1 fr, σ.J]).Publishable tr' := multp_pub hR' hJ
  have hR2 : (node "multp" [PS_SIGN_ONE.randS1 fr, σ.S]).Publishable tr' := multp_pub hR' hS
  have hh : (node "H4" [node "H3" [σ.R, σ.S, σ.T, σ.W, σ.nv], σ.m, σ.J,
      node "multp" [node "PRF" [σ.DAASeed, σ.Ki, σ.cnt], σ.J], σ.bsn,
      node "multp" [PS_SIGN_ONE.randS1 fr, σ.J], node "multp" [PS_SIGN_ONE.randS1 fr, σ.S],
      PS_SIGN_ONE.nt fr]).Publishable tr' :=
    node_pub (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hc'
      · exact hmm
      · exact hJ
      · exact hK
      · exact hbsn
      · exact hR1
      · exact hR2
      · exact hN')
  rule_concs PS_SIGN_ONE
  simp only [PS_SIGN_ONE.PSResp, PS_SIGN_ONE.K, PS_SIGN_ONE.h, PS_SIGN_ONE.s, PS_SIGN_ONE.R1, PS_SIGN_ONE.R2,
    PS_SIGN_ONE.c, PS_SIGN_ONE.tsk, tuple, hpair, hH1, hmultp, hH3, hH4, hsf, hPRF]
  exact chan_of_pub (pair2_pub hsid' (pair2_pub (pub_publishable "PSSignResp" _) (pair2_pub hK (pair2_pub hh
    (pair2_pub hs' hN'))))) (fun y hy => sid_ne_cre hsid hy)⟩

theorem as_sign_two_ok : RuleInv AS_SIGN_TWO pubL := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [AS_SIGN_TWO])
  simp only [AS_SIGN_TWO, List.getElem_cons_zero] at h0
  have h1 := prem_at hprems 1 (by simp [AS_SIGN_TWO])
  simp only [AS_SIGN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  simp only [Prem.fact, stateInv_user] at h0 h1
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, AS_SIGN_TWO], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs AS_SIGN_TWO
    trivial
  have hsid : isFresh σ.sid = true := by simp only [AS_SIGN_TWO] at hwf; exact hwf.2.2.1
  have hm := Bytes.Publishable.mono_fast _ _ _ hle (sid_pub hsid h0)
  simp only [AS_SIGN_TWO.PSResp, AS_SIGN_TWO.s, tuple, hpair, hH1, hsf] at hm
  obtain ⟨-, hm⟩ := pair_pub hm
  obtain ⟨-, hm⟩ := pair_pub hm
  obtain ⟨hK, hm⟩ := pair_pub hm
  obtain ⟨hh, hm⟩ := pair_pub hm
  obtain ⟨hss, hnt⟩ := pair_pub hm
  have hst := fun x hx => Bytes.Publishable.mono_fast x _ _ hle (h1 x hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hH1] at hst
  obtain ⟨hR, hS, hT, hW, hJ, hnv, hmm⟩ := hst
  intro o ho
  simp only [AS_SIGN_TWO, List.mem_singleton] at ho
  subst ho
  simp only [AS_SIGN_TWO.sigma, AS_SIGN_TWO.s, tuple, hpair, hH1, hsf]
  pubs⟩

/-- A rule without conclusions and outputs, whose actions have trivial invariants. -/
theorem noout_ok (r : Rule Fact Action) (hc : ∀ σ fr, r.concs σ fr = []) (ho : ∀ σ fr, r.outs σ fr = [])
    (ha : ∀ σ fr tr, ∀ a ∈ r.actions σ fr, ActInv.inv a ((r.actions σ fr).map LAction.user) tr) :
    RuleInv r pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by rw [eventInv_mkInstance]; exact ha σ fr tr, fun tr' _ _ _ => ⟨by simp [hc], by simp [ho]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOut_ok.toP⟩
  · exact ⟨_, chanIn_ok.toP⟩
  · exact ⟨_, issuer_setup_ok.toP⟩
  · exact ⟨_, issuer_key_reveal_ok.toP⟩
  · exact ⟨_, platform_corrupt_ok.toP⟩
  · exact ⟨_, reveal_tsk_ok.toP⟩
  · exact ⟨_, platform_setup_ok.toP⟩
  · exact ⟨_, issuer_join_one_ok.toP⟩
  · exact ⟨_, as_join_one_ok.toP⟩
  · exact ⟨_, ps_join_one_ok⟩
  · exact ⟨_, as_join_two_ok.toP⟩
  · exact ⟨_, issuer_join_two_ok.toP⟩
  · exact ⟨_, as_join_three_ok.toP⟩
  · exact ⟨_, ps_join_two_ok.toP⟩
  · exact ⟨_, as_join_four_ok.toP⟩
  · exact ⟨_, verifier_sign_one_ok.toP⟩
  · exact ⟨_, as_sign_one_ok⟩
  · exact ⟨_, ps_sign_one_ok.toP⟩
  · exact ⟨_, as_sign_two_ok.toP⟩
  all_goals exact ⟨_, (noout_ok _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ a ha => by
    cases a <;> first | trivial | (simp [VERIFIER_VERIFY_ONE_WITH_STATE, VERIFIER_VERIFY_ONE_NO_STATE, LINK,
      DEANONYMISE] at ha))).toP⟩

/-! ## The lemmas -/

section Analysis

variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

omit hinv in
theorem prefix_erase_le' (i : Nat) : (trP.prefix i).erase ≤ trP.erase :=
  Trace.erase.mono _ _ (Trace.prefix_le trP i)

omit hinv in
/-- Labels on two prefixes agree (for values well-formed on both). -/
theorem label_pfx {x : Bytes} {i j : Nat} (hi : x.WellFormed (trP.prefix i)) (hj : x.WellFormed (trP.prefix j)) :
    x.label (trP.prefix i) = x.label (trP.prefix j) := by
  rw [Bytes.label.mono x _ trP (Trace.prefix_le trP i) hi, Bytes.label.mono x _ trP (Trace.prefix_le trP j) hj]

omit hinv in
/-- Usages on two prefixes agree (for values well-formed on both). -/
theorem usage_pfx {x : Bytes} {i j : Nat} (hi : x.WellFormed (trP.prefix i)) (hj : x.WellFormed (trP.prefix j)) :
    x.usage (trP.prefix i) = x.usage (trP.prefix j) := by
  rw [Bytes.usage.mono x _ trP (Trace.prefix_le trP i) hi, Bytes.usage.mono x _ trP (Trace.prefix_le trP j) hj]

omit hinv in
/-- A label corrupt on a prefix's trace is corrupt on the trace. -/
theorem corrupt_up {L : Label} {i : Nat} (h : L.IsCorrupt (trP.prefix i).erase) : L.IsCorrupt trP.erase :=
  L.isCorrupt_mono _ _ (prefix_erase_le' i) h

/-- What a logged `Running(PS, I, n)` says (`RunD`), with its rule instance. -/
theorem run_data {PS I n : Bytes} {j : Nat} (h : ActionAt trP.erase j (LAction.user (Action.Running PS I n))) :
    ∃ ri : RuleInstance Action, trP.erase.EventLoggedAt ri j ∧ LAction.user (Action.Running PS I n) ∈ ri.actions ∧
      RunD PS I n ri.actions (trP.prefix j) := by
  obtain ⟨ri, hri, hm, hinv'⟩ := act_inv hinv h
  exact ⟨ri, hri, hm, hinv'⟩

omit hinv in
/-- The issuer's key is not the randomizer of a signature. -/
theorem isk_not_sign {I k : Bytes} {i : Nat} (h : iskInv I k (trP.prefix i)) (hs : SignRand trP.erase k) : False := by
  obtain ⟨-, -, -, p, rfl, ri, hri, hn⟩ := h
  obtain ⟨p', he, ri', hri', hn'⟩ := hs
  obtain rfl := freshAt_inj he
  have := eventLoggedAt_unique (eventLoggedAt_later (prefix_erase_le' i) hri) hri'
  subst this
  rw [hn] at hn'
  exact absurd hn' (by decide)

omit hinv in
theorem fresh_ne_node {x : Bytes} (hx : isFresh x = true) {f : String} {args : List Bytes} (h : x = node f args) :
    False := by
  rw [h, isFresh_node] at hx; cases hx

omit hinv in
/-- The arguments of a corrupt generic node are corrupt. -/
theorem gen_corrupt_args {tr : ProofTrace} {trL : ExecTrace} {f : String} {args : List Bytes}
    (hs : shape f args = .other) (hd : f ∉ destructors) (hpk : f ≠ "pk")
    (h : ((node f args).label tr).IsCorrupt trL) : ∀ a ∈ args, (a.label tr).IsCorrupt trL := by
  rw [node_label] at h
  unfold labelRule at h
  simp only [hd, hpk, or_self, ↓reduceIte, hs] at h
  exact foldr_meet_corrupt h

omit hinv in
/-- **A known credential part `B = multp(isk, A)`**, `A = multp(cr, P1)` (its label on some prefix is corrupt):
    the issuer's key is revealed, or the issuer issued a credential `<'creI', A, B, C'>` to a platform whose
    endorsement key is revealed. -/
theorem B_corrupt {I isk cr P1 : Bytes} {i j : Nat} (hisk : iskInv I isk (trP.prefix i))
    (hBi : (node "multp" [isk, node "multp" [cr, P1]]).Invariant (trP.prefix j))
    (hB : ((node "multp" [isk, node "multp" [cr, P1]]).label (trP.prefix j)).IsCorrupt trP.erase) :
    (iskL I).IsCorrupt trP.erase ∨ ∃ PS' I' C' j' r, ActionAt trP.erase j' (LAction.user (Action.Running PS' I'
      (creI (node "multp" [cr, P1]) (node "multp" [isk, node "multp" [cr, P1]]) C'))) ∧
      ActionAt trP.erase r (LAction.user (Action.RevealEK PS')) := by
  have hiF := isk_fresh hisk
  rcases multp_corrupt hB with hL | ⟨hic, -⟩
  · rcases hL with ⟨hs, -⟩ | ⟨-, a, b, c, he⟩ | ⟨⟨a, b, c, he⟩, -⟩ | ⟨k, rest, seed, Ki, cnt, he, -⟩ |
      ⟨-, PS', I', C', j', r, hj', hr⟩ | ⟨⟨a, b, he⟩, -⟩
    · exact (isk_not_sign hisk hs).elim
    · exact absurd (node_inj he).1 (by decide)
    · exact (fresh_ne_node hiF he).elim
    · exact (fresh_ne_node hiF he).elim
    · exact .inr ⟨PS', I', C', j', r, hj', hr⟩
    · exact (fresh_ne_node hiF he).elim
  · have hw := Bytes.wellFormed_of_invariant _ _ (node_args_inv hBi isk (by simp))
    rw [label_pfx hw (Bytes.wellFormed_of_invariant _ _ hisk.1), hisk.2.1] at hic
    exact .inl hic

/-- **The issuer issued a credential whose `C` has the summand `multp(multp(cr, isk), multp(P1, tsk))` for
    `PS`'s `tsk`**: its check `v = vPrime` (restriction `equality`) needed `multp(H2(pk(k), …), tsk)` for the
    endorsement key `k` of its platform, which only `PS` published (or `tsk` or `PS`'s key is revealed); so
    the issuer issued the credential to `PS`. -/
theorem issued {I PS isk cr P1 tsk PS'' I'' A'' B'' : Bytes} {i j : Nat}
    (hres : ∀ j x y, ActionAt trP.erase j (LAction.user (Action.Eq x y)) → x = y)
    (hisk : iskInv I isk (trP.prefix i)) (htsk : tskInv PS tsk (trP.prefix i))
    (hj : ActionAt trP.erase j (LAction.user (Action.Running PS'' I'' (creI A'' B''
      (node "plus" [B'', node "multp" [node "multp" [cr, isk], node "multp" [P1, tsk]]]))))) :
    (∃ j, ActionAt trP.erase j (LAction.user (Action.Running PS I (creI (node "multp" [cr, P1])
      (node "multp" [isk, node "multp" [cr, P1]]) (node "plus" [node "multp" [isk, node "multp" [cr, P1]],
        node "multp" [node "multp" [cr, isk], node "multp" [P1, tsk]]]))))) ∨
    (iskL I).IsCorrupt trP.erase ∨ (ekL PS).IsCorrupt trP.erase ∨ (tskL PS).IsCorrupt trP.erase := by
  obtain ⟨ri, hri, hmem, hrun⟩ := run_data hinv hj
  obtain ⟨-, cr2, P12, isk2, Q22, -, hn, hisk2, -, hcond⟩ := hrun
  unfold creI at hn
  simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hn
  obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl⟩ := hn
  obtain ⟨tsk2, k, rest, hQ, hpub, hek⟩ := hcond (fun x y hm => hres j x y ⟨ri, hri, hm⟩)
  simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hQ
  obtain ⟨rfl, rfl⟩ := hQ
  -- the platform `PS''` of the issuer's session is `PS`, unless a key is revealed
  have hconc : PS'' = PS ∨ (ekL PS).IsCorrupt trP.erase ∨ (tskL PS).IsCorrupt trP.erase := by
    have hc := corrupt_up (corrupt_of_canFlow hpub.2)
    rcases multp_corrupt hc with hL | ⟨-, htc⟩
    · rcases hL with ⟨⟨p, he, -⟩, -⟩ | ⟨hf, -⟩ | ⟨⟨a, b, c, he⟩, -⟩ |
        ⟨k', rest', seed, Ki, cnt, hx, hy, p, hp, ri0, hri0, hn0, h, hh, PS0, hat⟩ | ⟨hf, -⟩ | ⟨⟨a, b, he⟩, -⟩
      · exact (fresh_ne_node (by rw [he]; exact isFresh_freshAt p) rfl).elim
      · exact (fresh_ne_node hf rfl).elim
      · exact absurd (node_inj he).1 (by decide)
      · simp only [node_eq_node, List.cons.injEq, true_and] at hx
        obtain ⟨⟨hk', -⟩, -⟩ := hx
        subst hk'
        obtain ⟨seed', Ki', cnt', hx', hsi, hsl, -, -, p', hp', ri', hri', hn', hall⟩ := htsk
        rw [hx'] at hy
        simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hy
        have hpp : p' = p := freshAt_inj (hp'.symm.trans (hy.1.trans hp))
        rw [hpp] at hri'
        have hri_eq := eventLoggedAt_unique (eventLoggedAt_later (prefix_erase_le' i) hri') hri0
        rw [← hri_eq] at hh
        obtain ⟨f, hf, hfP⟩ := hall h hh
        have hf' := at_later (prefix_erase_le' i) hf
        rw [hat] at hf'
        have hfeq : f = LFact.user (Fact.F_PSEk PS0 k) := by
          injection hf' with h1
          injection h1 with h2
          exact h2.symm
        have hPS0 : PS0 = PS := hfP PS0 k hfeq
        rw [hPS0] at hat
        -- `k` is `PS`'s endorsement key, and `PS''`'s
        have hk1 : ekInv PS k (trP.prefix h) := stored_inv hinv hat
        have hw1 := Bytes.wellFormed_of_invariant _ _ hk1.1
        have hw2 := Bytes.wellFormed_of_invariant _ _ hek.1
        rcases hk1.2.2 with hu1 | hc1
        · rcases hek.2.2 with hu2 | hc2
          · rw [usage_pfx hw1 hw2, hu2] at hu1
            exact .inl (ekU_inj hu1)
          · rw [← label_pfx hw1 hw2, hk1.2.1] at hc2
            exact .inr (.inl (corrupt_up (corrupt_of_canFlow hc2)))
        · rw [hk1.2.1] at hc1
          exact .inr (.inl (corrupt_up (corrupt_of_canFlow hc1)))
      · exact (fresh_ne_node hf rfl).elim
      · exact absurd (node_inj he).1 (by decide)
    · -- `tsk` is known: its seed is
      obtain ⟨seed', Ki', cnt', rfl, hsi, hsl, -, -, -⟩ := htsk
      have hsc := gen_corrupt_args rfl (by decide) (by decide) htc seed' (by simp)
      have hw1 := Bytes.wellFormed_of_invariant _ _ hsi
      have hw2 : seed'.WellFormed (trP.prefix j) := by
        have := node_args_inv hpub.1 (node "PRF" [seed', Ki', cnt']) (by simp)
        exact Bytes.wellFormed_of_invariant _ _ (node_args_inv this seed' (by simp))
      rw [← label_pfx hw1 hw2, hsl] at hsc
      exact .inr (.inr hsc)
  rcases hconc with rfl | hc | hc
  · -- the issuer `I''` of `isk` is `I`
    have hw1 := Bytes.wellFormed_of_invariant _ _ hisk.1
    have hw2 := Bytes.wellFormed_of_invariant _ _ hisk2.1
    rcases hisk.2.2.1 with hu1 | hc1
    · rcases hisk2.2.2.1 with hu2 | hc2
      · rw [usage_pfx hw1 hw2, hu2] at hu1
        obtain rfl := iskU_inj hu1
        exact .inl ⟨j, hj⟩
      · rw [← label_pfx hw1 hw2, hisk.2.1] at hc2
        exact .inr (.inl (corrupt_up (corrupt_of_canFlow hc2)))
    · rw [hisk.2.1] at hc1
      exact .inr (.inl (corrupt_up (corrupt_of_canFlow hc1)))
  · exact .inr (.inr (.inl hc))
  · exact .inr (.inr (.inr hc))

/-- **The credential of a `Commit`** (`ComD`): the issuer issued it to `PS`, or the issuer's key, `PS`'s
    endorsement key or `PS`'s DAA key is revealed. -/
theorem com_main {I PS A B C : Bytes} {i : Nat}
    (hres : ∀ j x y, ActionAt trP.erase j (LAction.user (Action.Eq x y)) → x = y)
    (h : ComD I PS A B C (trP.prefix i)) :
    (∃ j, ActionAt trP.erase j (LAction.user (Action.Running PS I (creI A B C)))) ∨
    (iskL I).IsCorrupt trP.erase ∨ (ekL PS).IsCorrupt trP.erase ∨ (tskL PS).IsCorrupt trP.erase := by
  obtain ⟨isk, cr, P1, tsk, rfl, rfl, rfl, hisk, htsk, hcase⟩ := h
  rcases hcase with ⟨j, hj⟩ | hek | hik | ⟨hA, hB, hC⟩
  · exact .inl ⟨j, actionAt_later (prefix_erase_le' i) hj⟩
  · exact .inr (.inr (.inl (corrupt_up hek)))
  · exact .inr (.inl (corrupt_up hik))
  -- the attacker knows `A`, `B` and `C`
  have hiF := isk_fresh hisk
  rcases B_corrupt hisk hB.1 (corrupt_up (corrupt_of_canFlow hB.2)) with hik | ⟨PS', I', C', j', r, hj', hr⟩
  · exact .inr (.inl hik)
  -- `cr` is the fresh value of the issuer's step for `PS'`
  have hcrF : isFresh cr = true := by
    obtain ⟨_, _, _, hrun⟩ := run_data hinv hj'
    obtain ⟨-, cr2, P12, isk2, Q22, hcr2, hn, -⟩ := hrun
    unfold creI at hn
    simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hn
    rw [hn.1.1, hcr2]
    exact isFresh_freshAt _
  -- the summand `X = multp(multp(cr, isk), multp(P1, tsk))` of `C`
  have hX := gen_args_pub rfl (by decide) (by decide) hC
    (node "multp" [node "multp" [cr, isk], node "multp" [P1, tsk]]) (by simp)
  rcases multp_corrupt (corrupt_up (corrupt_of_canFlow hX.2)) with hL | ⟨hci, -⟩
  · rcases hL with ⟨⟨p, he, -⟩, -⟩ | ⟨hf, -⟩ | ⟨⟨a, b, c, he⟩, -⟩ | ⟨k, rest, seed, Ki, cnt, he, -⟩ | ⟨hf, -⟩ |
      ⟨-, PS'', I'', A'', B'', j'', r'', hj'', hr''⟩
    · exact (fresh_ne_node (by rw [he]; exact isFresh_freshAt p) rfl).elim
    · exact (fresh_ne_node hf rfl).elim
    · exact absurd (node_inj he).1 (by decide)
    · exact absurd (node_inj he).1 (by decide)
    · exact (fresh_ne_node hf rfl).elim
    · exact issued hinv hres hisk htsk hj''
  · -- `multp(cr, isk)` is known
    rcases multp_corrupt hci with hL | ⟨-, hic⟩
    · rcases hL with ⟨-, AS0, PS0, A0, B0, C0, D0, ⟨h, hst⟩, hy⟩ | ⟨-, a, b, c, he⟩ | ⟨⟨a, b, c, he⟩, -⟩ |
        ⟨k, rest, seed, Ki, cnt, he, -⟩ | ⟨-, PS4, I4, C4, j4, r4, hj4, -⟩ | ⟨⟨a, b, he⟩, -⟩
      · -- `isk` is a part of a stored credential: as a fresh value, it is publishable
        have hcre : ascreInv _ (trP.prefix h) := stored_inv hinv hst
        have hp := hcre.2 A0 B0 C0 D0 rfl isk (by rcases hy with rfl | rfl | rfl | rfl <;> simp) hiF
        have hc := corrupt_of_canFlow hp.2
        rw [label_pfx (Bytes.wellFormed_of_invariant _ _ hp.1) (Bytes.wellFormed_of_invariant _ _ hisk.1),
          hisk.2.1] at hc
        exact .inr (.inl (corrupt_up hc))
      · exact (fresh_ne_node hiF he).elim
      · exact (fresh_ne_node hcrF he).elim
      · exact (fresh_ne_node hcrF he).elim
      · obtain ⟨_, _, _, hrun⟩ := run_data hinv hj4
        obtain ⟨-, cr2, P12, isk2, Q22, -, hn, -⟩ := hrun
        unfold creI at hn
        simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hn
        exact (fresh_ne_node hiF hn.1).elim
      · exact (fresh_ne_node hcrF he).elim
    · have hw := Bytes.wellFormed_of_invariant _ _
        (node_args_inv (node_args_inv hX.1 (node "multp" [cr, isk]) (by simp)) isk (by simp))
      rw [label_pfx hw (Bytes.wellFormed_of_invariant _ _ hisk.1), hisk.2.1] at hic
      exact .inr (.inl hic)

omit hinv in
theorem prefix_len {j : Nat} (h : j ≤ trP.length) : (trP.prefix j).length = j := by
  rw [Trace.length_prefix]; omega

/-- Two `Running` actions for credentials with the same `A` are the same issuer step's: same platform. -/
theorem run_same {PS I PS' I' A B C B' C' : Bytes} {j1 j2 : Nat}
    (h1 : ActionAt trP.erase j1 (LAction.user (Action.Running PS I (creI A B C))))
    (h2 : ActionAt trP.erase j2 (LAction.user (Action.Running PS' I' (creI A B' C'))))  : PS' = PS := by
  obtain ⟨ri1, hri1, hm1, hL1, cr1, P11, isk1, Q21, hcr1, hn1, -, huniq1, -⟩ := run_data hinv h1
  obtain ⟨ri2, hri2, hm2, hL2, cr2, P12, isk2, Q22, hcr2, hn2, -⟩ := run_data hinv h2
  unfold creI at hn1 hn2
  simp only [node_eq_node, List.cons.injEq, true_and, and_true] at hn1 hn2
  have he : cr1 = cr2 := by
    have := hn1.1.symm.trans hn2.1
    simp only [node_eq_node, List.cons.injEq, true_and, and_true] at this
    exact this.1
  rw [hcr1, hcr2] at he
  have hj1 := actionAt_le_length' h1
  have hj2 := actionAt_le_length' h2
  have e := freshAt_inj he
  rw [prefix_len (by omega), prefix_len (by omega)] at e
  rw [prefix_len (by omega)] at hL1
  rw [prefix_len (by omega)] at hL2
  obtain rfl : j1 = j2 := by omega
  obtain rfl := eventLoggedAt_unique hri1 hri2
  exact (huniq1 PS' I' _ hm2).1

end Analysis

/-- **A `Commit(I, PS, n)`** in a trace that satisfies the restrictions: the issuer issued `n` to `PS`
    (`Running(PS, I, n)`), or `I`'s key, `PS`'s endorsement key or `PS`'s DAA key is revealed; `I` and `PS` are
    `Honest` at the commit. -/
theorem commit_main {tr : ExecTrace} (hr : tr.Reachable transition) (hres : Restrictions tr) {I PS n : Bytes}
    {i : Nat} (hi : ActionAt tr i (LAction.user (Action.Commit I PS n))) :
    ((∃ j, ActionAt tr j (LAction.user (Action.Running PS I n))) ∨ (iskL I).IsCorrupt tr ∨ (ekL PS).IsCorrupt tr ∨
      (tskL PS).IsCorrupt tr) ∧
    ActionAt tr i (LAction.user (Action.Honest I)) ∧ ActionAt tr i (LAction.user (Action.Honest PS)) := by
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr hr
  obtain ⟨ri, hri, -, hact⟩ := act_inv hinv hi
  obtain ⟨hcom, hI, hPS⟩ := hact
  have heq : ∀ j x y, ActionAt trP.erase j (LAction.user (Action.Eq x y)) → x = y := hres.2.2.2.1
  obtain ⟨A, B, C, rfl, hd⟩ := hcom (fun x y hm => heq i x y ⟨ri, hri, hm⟩)
  exact ⟨com_main hinv heq hd, ⟨ri, hri, hI⟩, ⟨ri, hri, hPS⟩⟩

theorem weak_agreement_proof : weak_agreement := by
  intro tr hr _ hres a b n i hi
  try simp only [or_assoc]
  obtain ⟨h, hI, hPS⟩ := commit_main hr hres hi
  rcases h with ⟨j, hj⟩ | ⟨r, hr'⟩ | ⟨r, hr'⟩ | ⟨r, hr'⟩
  · exact .inl ⟨n, j, hj⟩
  · exact .inr (.inl ⟨a, r, hr', hI⟩)
  · exact .inr (.inr (.inl ⟨b, r, hr', hPS⟩))
  · exact .inr (.inr (.inr ⟨b, r, hr', hPS⟩))

theorem ni_agreement_proof : ni_agreement := by
  intro tr hr _ hres a b n i hi
  try simp only [or_assoc]
  obtain ⟨h, hI, hPS⟩ := commit_main hr hres hi
  rcases h with ⟨j, hj⟩ | ⟨r, hr'⟩ | ⟨r, hr'⟩ | ⟨r, hr'⟩
  · exact .inl ⟨j, hj⟩
  · exact .inr (.inl ⟨a, r, hr', hI⟩)
  · exact .inr (.inr (.inl ⟨b, r, hr', hPS⟩))
  · exact .inr (.inr (.inr ⟨b, r, hr', hPS⟩))

theorem secrecy_cre_proof : secrecy_cre := by
  intro tr hr _ hres I PS x i hi
  try simp only [or_assoc]
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr hr
  obtain ⟨ri, hri, -, hact⟩ := act_inv hinv hi
  obtain ⟨hsec, hI, hPS⟩ := hact
  have heq : ∀ j x y, ActionAt trP.erase j (LAction.user (Action.Eq x y)) → x = y := hres.2.2.2.1
  obtain ⟨A, B, C, rfl, hd⟩ := hsec (fun x y hm => heq i x y ⟨ri, hri, hm⟩)
  have hI' : ActionAt trP.erase i (LAction.user (Action.Honest I)) := ⟨ri, hri, hI⟩
  have hPS' : ActionAt trP.erase i (LAction.user (Action.Honest PS)) := ⟨ri, hri, hPS⟩
  rcases com_main hinv heq hd with ⟨j1, hj1⟩ | ⟨r, hr'⟩ | ⟨r, hr'⟩ | ⟨r, hr'⟩
  · by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K (node "pair" [A, node "pair" [B, C]]) : LAction Action)
    · obtain ⟨k, hk⟩ := hK
      obtain ⟨hxi, hxc⟩ := known_corrupt hinv hk
      obtain ⟨isk, cr, P1, tsk, rfl, rfl, rfl, hisk, -⟩ := hd
      have hBC := gen_corrupt_args rfl (by decide) (by decide) hxc _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      have hBi := node_args_inv (node_args_inv hxi _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
        (node "multp" [isk, node "multp" [cr, P1]]) (by simp)
      have hBc := gen_corrupt_args rfl (by decide) (by decide) hBC (node "multp" [isk, node "multp" [cr, P1]]) (by simp)
      rcases B_corrupt hisk hBi hBc with ⟨r, hr'⟩ | ⟨PS', I', C', j2, r, hj2, hr'⟩
      · exact .inr (.inl ⟨I, r, hr', hI'⟩)
      · obtain rfl := run_same hinv hj1 hj2
        exact .inr (.inr (.inl ⟨PS', r, hr', hPS'⟩))
    · exact .inl hK
  · exact .inr (.inl ⟨I, r, hr', hI'⟩)
  · exact .inr (.inr (.inl ⟨PS, r, hr', hPS'⟩))
  · exact .inr (.inr (.inr ⟨PS, r, hr', hPS'⟩))

end Auth3

end ISOIEC_20008_2013_2_ECC_DAA_FIXED

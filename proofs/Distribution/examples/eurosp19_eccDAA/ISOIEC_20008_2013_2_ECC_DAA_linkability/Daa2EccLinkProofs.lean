/- Adapted from `Distribution/examples/eurosp19_eccDAA/ISOIEC_20008_2013_2_ECC_DAA/Daa2EccProofs.lean`: the same proofs, of the lemmas of
   `examples/eurosp19-eccDAA/ISOIEC_20008_2013_2_ECC_DAA.linkability.spthy`. -/
/-
  The lemmas `aliveness`, `weak_agreement_any_reveal` and
  `ni_agreement_any_reveal` of `examples/eurosp19-eccDAA/ISOIEC_20008_2013_2_ECC_DAA.spthy`, proven
  with DyLean's methodology, without hypotheses.

  Labels (`TamarinDyLean/ProtocolProofs/DeepEqs.lean`): `multp(x, y)` has the role `recSig`, so it has `x`'s label
  (the signatures send `multp(~l, B)` with a public `~l` and a secret credential part `B`); every
  other user symbol is generic, and the theory's seven equations keep publishability, as their results
  are constants or are reached through arguments of generic symbols and first arguments of `multp`.
  The issuer's key `~isk` is corrupt once revealed (`IssuerKeyReveal(I)`), or once some platform's
  endorsement key is revealed after the issuer ran a join (`Create(I)`): the attacker then decrypts a
  credential. A platform's endorsement key `~sk_ek` is corrupt once revealed (`RevealEK(PS)`), and its
  usage names the platform. Every other fresh value is public. The encryption predicate of an
  endorsement key of `PS`: a credential `<'creI', <A, multp(isk, A), C>>` comes with
  `Running(PS, I, <'creI', A, B, C>)` and `Create(I)` for the issuer `I` that `isk` belongs to (its
  usage); a request `<'ISSUER_REQ', x>` has a public `x`. Messages on the secure channel are
  publishable, except the platform's credential `<'cre', …>`.

  A `Commit(I, PS, <'creI', A, B, C>)` of `AS_JOIN_FOUR` passed `verifyCre(A, B, C, D, ipk) = accept`
  (restriction `equality`), so `B = multp(isk, A)` and `ipk = pk(isk)` with `!F_IssuerPK(I, ipk)`:
  `isk` is `I`'s key. The credential reached the AS from `PS_JOIN_TWO`, which received
  `aenc(<'creI', <A, B, C>>, pk(sk_ek))` from `AS_JOIN_THREE`, which received it from the network:
  it is publishable. Either its message is publishable, so `B` and hence `isk` are corrupt, or it is
  honest under `PS`'s key (otherwise `RevealEK(PS)`), so `Running(PS, I', …)` and `Create(I')` are
  logged for the issuer `I'` of `isk`, which is `I` (otherwise `isk` is corrupt).
-/
import Distribution.examples.eurosp19_eccDAA.ISOIEC_20008_2013_2_ECC_DAA_linkability.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DeepEqs

open DY Tamarin
open Tamarin.Notation

namespace ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY

namespace Auth

#tamarin_proof_traces roles [("multp", .recSig)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory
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

/-- The issuer's key: corrupt once `IssuerKeyReveal(I)` is logged, or once some endorsement key is
    revealed and the issuer ran a join (`Create(I)`). -/
def iskL (I : Bytes) : Label where
  IsCorrupt tr := (∃ r, ActionAt tr r (LAction.user (Action.IssuerKeyReveal I))) ∨
    ((∃ C r, ActionAt tr r (LAction.user (Action.RevealEK C))) ∧ ∃ j, ActionAt tr j (LAction.user (Action.Create I)))
  isCorrupt_mono _ _ hle := fun h => h.imp (fun ⟨r, h⟩ => ⟨r, actionAt_later hle h⟩)
    (fun ⟨⟨C, r, h1⟩, ⟨j, h2⟩⟩ => ⟨⟨C, r, actionAt_later hle h1⟩, ⟨j, actionAt_later hle h2⟩⟩)

/-- A credential encrypted under `PS`'s endorsement key was issued to `PS` by the issuer `I` of its
    key `isk`, which logged `Running(PS, I, m)` and `Create(I)`. -/
def CreOK [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (PS m : Bytes) (tr : ProofTrace) : Prop :=
  ∀ cre, m = ⟪pub "creI", cre⟫ → ∃ I isk A C, isk.WellFormed tr ∧ isk.HasUsage (iskU I) tr ∧
    isk.label tr = iskL I ∧ cre = ⟪A, multp(isk, A), C⟫ ∧
    (∃ j, ActionAt tr.erase j (LAction.user (Action.Running PS I m))) ∧
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Create I))

instance preds : AppPreds where
  encPred u m tr := (∀ x, m = ⟪pub "ISSUER_REQ", x⟫ → x.WellFormed tr ∧ (x.label tr).CanFlow Label.pub tr.erase) ∧
    ∀ PS, u = ekU PS → CreOK PS m tr
  signPred _ _ _ := True
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h
    refine ⟨fun x hx => ?_, fun PS hu cre hm => ?_⟩
    rotate_left
    · obtain ⟨I, isk, A, C, hwf, hu, hl, hc, ⟨j, hj⟩, ⟨j', hj'⟩⟩ := h.2 PS hu cre hm
      have hle' := Trace.erase.mono _ _ hle
      exact ⟨I, isk, A, C, Bytes.WellFormed.mono isk tr1 tr2 hle hwf, Bytes.HasUsage.mono isk _ tr1 tr2 hwf hle hu,
        by rw [← Bytes.label.mono isk tr1 tr2 hle hwf]; exact hl, hc, ⟨j, actionAt_later hle' hj⟩,
        ⟨j', actionAt_later hle' hj'⟩⟩
    obtain ⟨hwf, hc⟩ := h.1 x hx
    exact ⟨Bytes.WellFormed.mono x tr1 tr2 hle hwf, by
      rw [← Bytes.label.mono x tr1 tr2 hle hwf]
      exact Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ hle) hc⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A message on the secure channel from `a`: invariant, and publishable, unless it is a platform's
    credential `<'cre', <A, B, C, D>>`, which `a` decrypted from a publishable
    `aenc(<'creI', <A, B, C>>, pk(sk))` under its endorsement key `sk`. -/
def chanInv (a x : Bytes) (tr : ProofTrace) : Prop :=
  x.Invariant tr ∧ (x.Publishable tr ∨ ∃ A B C D, x = ⟪pub "cre", ⟪A, B, C, D⟫⟫ ∧
    ∃ sk, (sk.Invariant tr ∧ sk.label tr = ekL a ∧ sk.HasUsage (ekU a) tr) ∧
      (aenc(⟪pub "creI", ⟪A, B, C⟫⟫, pk(sk))).Publishable tr)

/-- The issuer's key. -/
def iskInv (I k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = iskL I ∧ k.HasUsage (iskU I) tr

/-- A platform's endorsement key. -/
def ekInv (PS k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = ekL PS ∧ k.HasUsage (ekU PS) tr

theorem chanInv_later {a x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chanInv a x tr1) :
    chanInv a x tr2 :=
  ⟨Bytes.Invariant.mono_fast x tr1 tr2 hle h.1, h.2.imp (Bytes.Publishable.mono_fast x tr1 tr2 hle)
    (fun ⟨A, B, C, D, hx, sk, hsk, hp⟩ => ⟨A, B, C, D, hx, sk, lift3 hle hsk, Bytes.Publishable.mono_fast _ tr1 tr2 hle hp⟩)⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_S a _ x => chanInv a x tr
    | .Sec a _ x => chanInv a x tr
    | .In_S a _ x => chanInv a x tr
    | .F_IssuerSK I k => iskInv I k tr
    | .F_IssuerPK I p => ∃ k, p = pk(k) ∧ iskInv I k tr
    | .F_IssuerKi _ x => x.Publishable tr
    | .F_IssuerGenerator _ x => x.Publishable tr
    | .F_BSN _ x => x.Publishable tr
    | .F_PSEk PS k => ekInv PS k tr
    | .F_PSPkEk PS p => ∃ k, p = pk(k) ∧ ekInv PS k tr
    | .F_PSTsk _ x => x.Publishable tr
    | .St_ISSUER_JOIN_ONE I _ _ _ => ∃ j, ActionAt tr.erase j (LAction.user (Action.Create I))
    | .F_ASCre _ _ cre => cre.Invariant tr
    | .St_AS_SIGN_ONE _ _ R S T W J nv m => ∀ x ∈ [R, S, T, W, J, nv, m], x.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Out_S a _ x => exact chanInv_later hle h
    | Sec a _ x => exact chanInv_later hle h
    | In_S a _ x => exact chanInv_later hle h
    | F_IssuerSK I k => exact lift3 hle h
    | F_IssuerPK I p => obtain ⟨k, hp, hk⟩ := h; exact ⟨k, hp, lift3 hle hk⟩
    | F_IssuerKi _ x => exact Bytes.Publishable.mono_fast x tr1 tr2 hle h
    | F_IssuerGenerator _ x => exact Bytes.Publishable.mono_fast x tr1 tr2 hle h
    | F_BSN _ x => exact Bytes.Publishable.mono_fast x tr1 tr2 hle h
    | F_PSEk PS k => exact lift3 hle h
    | F_PSPkEk PS p => obtain ⟨k, hp, hk⟩ := h; exact ⟨k, hp, lift3 hle hk⟩
    | F_PSTsk _ x => exact Bytes.Publishable.mono_fast x tr1 tr2 hle h
    | St_ISSUER_JOIN_ONE I _ _ _ => obtain ⟨j, hj⟩ := h; exact ⟨j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩
    | F_ASCre _ _ cre => exact Bytes.Invariant.mono_fast cre tr1 tr2 hle h
    | St_AS_SIGN_ONE _ _ R S T W J nv m => exact fun x hx => Bytes.Publishable.mono_fast x tr1 tr2 hle (h x hx)
    | _ => trivial

/-- What a `Commit(I, PS, n)` says: `Running(PS, I, n)` and `Create(I)` were logged, or the issuer's key
    or `PS`'s endorsement key is corrupt. -/
def CommitOK (I PS n : Bytes) (tr : ProofTrace) : Prop :=
  ((∃ j, ActionAt tr.erase j (LAction.user (Action.Running PS I n))) ∧
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Create I))) ∨
  (iskL I).IsCorrupt tr.erase ∨ (ekL PS).IsCorrupt tr.erase

/-- A `Commit(I, PS, n)` satisfies `CommitOK` once its sibling checks `Eq(x, y)` pass (restriction
    `equality`), and comes with `Honest(I)` and `Honest(PS)`. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Commit I PS n => ((∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) → CommitOK I PS n tr) ∧
        LAction.user (Action.Honest I) ∈ acts ∧ LAction.user (Action.Honest PS) ∈ acts
    | _ => True

/-! ## The trace invariant, and the attacker-knowledge theorem -/

#combine +toplevel into Trace.Invariant, Trace.publishable_of_baseAttackerKnows from
  DY.Network, DY.Random,
  DY.PersistentGlobalState.State (Tamarin.LFact Fact),
  DY.ProtocolEvent (Tamarin.RuleInstance Action)

/-- Without the seven equations of the theory (`RRule.deepB`), its equations are the builtins'. -/
theorem sig_knownD : KnownEqs ((sig.keep keepDeep).keep keepB) :=
  KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

instance : DHDrop := ⟨fun tr _ => dhDropAt_default (fun _ => rfl) tr⟩

instance : BPDrop := ⟨fun _ _ => Or.inl rfl⟩

theorem blindSyms_eq : (sig.keep keepDeep).blindSyms = [] := by decide

instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows :=
  Tamarin.App.attackerPublishable_deep sig_knownD (fun _ _ B hB => by rw [blindSyms_eq] at hB; cases hB)

#combine +toplevel into Bytes.publishable_of_attackerKnows from DY.Literal, DY.Random, App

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

theorem multp_role : AppRoles.role "multp" = some .recSig := by decide

/-- A publishable node: its arguments are publishable. -/
theorem node_pub {tr : ProofTrace} {f : String} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false := by first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    (node f args).Publishable tr := node_publishable h hpriv

/-- `multp(a, b)` with a publishable `a` and an invariant `b` is publishable (it has `a`'s label). -/
theorem multp_pub {tr : ProofTrace} {a b : Bytes} (ha : a.Publishable tr) (hb : b.Invariant tr) :
    (node "multp" [a, b]).Publishable tr := by
  have hr : "multp" ∉ reserved := by decide
  refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha.1
    · exact hb
  · rw [shape_role multp_role hr]; exact .inl trivial
  · rw [node_label, labelRule_recSig multp_role hr]; exact ha.2

/-- `multp(a, b)` is invariant if `a` and `b` are. -/
theorem multp_inv {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (node "multp" [a, b]).Invariant tr := by
  have hr : "multp" ∉ reserved := by decide
  refine (node_Invariant _ _ _).2 ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  · rw [shape_role multp_role hr]; exact .inl trivial

/-- `multp(a, b)` has `a`'s label. -/
theorem multp_label (a b : Bytes) (tr : ProofTrace) : (node "multp" [a, b]).label tr = a.label tr := by
  rw [node_label, labelRule_recSig multp_role (by decide)]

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

/-- The stored facts satisfy their invariants at their positions. -/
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

theorem inv_of_pub {tr : ProofTrace} {x : Bytes} (h : x.Publishable tr) : x.Invariant tr := h.1

/-- A value with the public label is publishable. -/
theorem pub_of_label {tr : ProofTrace} {x : Bytes} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr := ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩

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

/-- The issuer's fresh values: `~isk` (the third) is the issuer's key. -/
def issuerL (I : Bytes) : Nat → (Bytes → Label) × Usage
  | 2 => (fun _ => iskL I, iskU I)
  | _ => (fun _ => Label.pub, Usage.nothing)

theorem issuer_setup_ok : RuleInv ISSUER_SETUP (fun σ => issuerL σ.I) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, ISSUER_SETUP], fun tr' hle _ _ => ?_⟩
  have hK := lift3 hle (hfr 0 (by decide))
  have hP := lift3 hle (hfr 1 (by decide))
  have hI := lift3 hle (hfr 2 (by decide))
  have hB := lift3 hle (hfr 3 (by decide))
  simp only [issuerL] at hK hP hI hB
  have hK' := pub_of_label hK.1 hK.2.1
  have hP' := pub_of_label hP.1 hP.2.1
  have hB' := pub_of_label hB.1 hB.2.1
  have hIi := hI.1
  refine ⟨?_, ?_⟩
  · rule_concs ISSUER_SETUP
    · exact hI
    · exact ⟨_, rfl, hI⟩
    · exact hK'
    · exact hP'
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
  obtain ⟨hi, hl, -⟩ := lift3 hle h
  intro o ho
  simp only [ISSUER_KEY_REVEAL, List.mem_singleton] at ho
  subst ho
  refine ⟨hi, ?_⟩
  rw [hl]
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.IssuerKeyReveal σ.I) (by simp [ISSUER_KEY_REVEAL])
  exact fun trL hL _ => .inl ⟨j, actionAt_later hL hj⟩⟩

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

theorem reveal_tsk_ok : RuleInv REVEAL_TSK pubL := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := prem_at hprems 0 (by simp [REVEAL_TSK])
  simp only [REVEAL_TSK, List.getElem_cons_zero, List.getElem_cons_succ] at h
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, REVEAL_TSK], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs REVEAL_TSK
    trivial
  · have h' := Bytes.Publishable.mono_fast _ _ _ hle h
    intro o ho
    simp only [REVEAL_TSK, List.mem_singleton] at ho
    subst ho
    have hPS : σ.PS.Publishable tr' := isPub_publishable hwf.1 _
    simp only [tuple, hpair, hH1]
    pubs⟩

/-- An encryption of a publishable message under a public key is publishable. -/
theorem aenc_publishable_msg {tr : ProofTrace} {m k : Bytes} (hm : m.Publishable tr) (hk : k.Invariant tr) :
    (node "aenc" [m, node "pk" [k]]).Publishable tr :=
  aenc_publishable hm.1 hk (Bytes.wellFormed_of_invariant _ _ hk) (.inr hm)

/-- The components of a publishable pair are publishable. -/
theorem pair_pub {tr : ProofTrace} {a b : Bytes} (h : (node "pair" [a, b]).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨node_args_publishable (by decide) rfl (by decide) h a (by simp),
   node_args_publishable (by decide) rfl (by decide) h b (by simp)⟩

/-- The components of an invariant node are invariant. -/
theorem node_args_inv {tr : ProofTrace} {f : String} {args : List Bytes} (h : (node f args).Invariant tr) :
    ∀ a ∈ args, a.Invariant tr := ((node_Invariant f args tr).1 h).1

/-- A pair is no encryption. -/
theorem aenc_ne_pair {a b c d : Bytes} : node "aenc" [a, b] ≠ node "pair" [c, d] := fun h => by
  have := (node_inj h).1; exact absurd this (by decide)

/-- A message on the secure channel that is not tagged `'cre'` is publishable. -/
theorem chan_pub {tr : ProofTrace} {a x : Bytes} (h : chanInv a x tr) (hx : ∀ y, x ≠ ⟪pub "cre", y⟫) :
    x.Publishable tr := h.2.resolve_right (fun ⟨_, _, _, _, hy, _⟩ => hx _ hy)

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
    exact actionAt_of_logged hlog (a := Action.Create σ.I) (by simp [ISSUER_JOIN_ONE])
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
  exact ⟨h'.1, .inl h'⟩⟩

/-- The content `x` of a request `aenc(<'ISSUER_REQ', x>, pk(k))` that is publishable is publishable. -/
theorem req_pub {tr : ProofTrace} {x k : Bytes}
    (h : (node "aenc" [node "pair" [pub "ISSUER_REQ", x], node "pk" [k]]).Publishable tr) : x.Publishable tr := by
  obtain ⟨hmi, henc⟩ := aenc_inv h
  have hxi := node_args_inv hmi x (by simp)
  rcases henc with ⟨-, hp⟩ | hp
  · obtain ⟨hwf, hc⟩ := hp.1 x (by simp [tuple, hpair])
    exact ⟨hxi, hc⟩
  · exact (pair_pub hp).2

theorem ps_join_one_ok : RuleInv PS_JOIN_ONE pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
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
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, PS_JOIN_ONE], fun tr' hle _ _ => ⟨?_, by simp [PS_JOIN_ONE]⟩⟩
  have hD := lift3 hle (hfr 0 (by decide))
  have hC := lift3 hle (hfr 1 (by decide))
  have hU := lift3 hle (hfr 2 (by decide))
  have hD' := pub_of_label hD.1 hD.2.1
  have hC' := pub_of_label hC.1 hC.2.1
  have hU' := pub_of_label hU.1 hU.2.1
  have hskI := (lift3 hle (show ekInv σ.PS σ.sk_ek tr from h2)).1
  have hKi := Bytes.Publishable.mono_fast _ _ _ hle h1
  have hP1 := Bytes.Publishable.mono_fast _ _ _ hle h4
  obtain ⟨k, hk, hki⟩ := h3
  have hki' := (lift3 hle hki).1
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
  rule_concs PS_JOIN_ONE
  · refine ⟨?_, .inl ?_⟩
    all_goals
      simp only [PS_JOIN_ONE.Q2, PS_JOIN_ONE.v, PS_JOIN_ONE.w, PS_JOIN_ONE.gamma, PS_JOIN_ONE.tsk,
        PS_JOIN_ONE.U, PS_JOIN_ONE.pk_ek, tuple, hpair, hH1, hpk, hmultp, hplus, hU, hH2, hMAC, hPRF]
      pubs
  · trivial
  · trivial
  · simp only [PS_JOIN_ONE.tsk, hPRF]
    pubs⟩

theorem as_join_two_ok : RuleInv AS_JOIN_TWO pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [AS_JOIN_TWO])
  simp only [AS_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  simp only [Prem.fact, stateInv_user] at h0
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, AS_JOIN_TWO], fun tr' hle _ _ => ⟨by simp [AS_JOIN_TWO], ?_⟩⟩
  have hm := chan_pub h0 (by
    intro y hy
    simp only [tuple, hpair, hH1, node_eq_node, List.cons.injEq, pub_eq_pub] at hy
    exact absurd hy.2.1 (by decide))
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

theorem pub_label (s : String) (tr : ProofTrace) : (pub s).label tr = Label.pub := by
  rw [pub, Literal.literalToBytes.label]

set_option hygiene false in
/-- Corrupt labels of terms built from values with corrupt labels. -/
macro "corrs" : tactic => `(tactic| repeat' (first
  | assumption
  | exact Label.isCorrupt_pub _
  | (rw [pub_label]; exact Label.isCorrupt_pub _)
  | (rw [multp_label])
  | (refine gen_corrupt rfl (by decide) (by decide) ?_; intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha;
     rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)))

/-- **The issuer's credential** `aenc(<'creI', <A, B, C>>, pk(k))` with `A = multp(cr, P1)`,
    `B = multp(isk, A)` and `C = plus(multp(isk, A), multp(multp(cr, isk), Q2))`, under the endorsement key
    `k` of `PS`, is publishable once `Running(PS, I, <'creI', A, B, C>)` and `Create(I)` are logged: it is
    honest if `k` has its usage, and its message is publishable otherwise (`RevealEK(PS)` and `Create(I)`
    corrupt the issuer's key). -/
theorem cred_pub {tr : ProofTrace} {I PS k cr P1 isk Q2 : Bytes}
    (hek : ekInv PS k tr) (hisk : iskInv I isk tr) (hcr : cr.Invariant tr ∧ cr.label tr = Label.pub)
    (hP1 : P1.Publishable tr) (hQ2 : Q2.Publishable tr)
    (hC : ∃ j, ActionAt tr.erase j (LAction.user (Action.Create I)))
    (hR : ∃ j, ActionAt tr.erase j (LAction.user (Action.Running PS I
      (node "pair" [pub "creI", node "pair" [node "multp" [cr, P1], node "pair" [node "multp" [isk, node "multp" [cr, P1]],
        node "plus" [node "multp" [isk, node "multp" [cr, P1]], node "multp" [node "multp" [cr, isk], Q2]]]]])))) :
    (node "aenc" [node "pair" [pub "creI", node "pair" [node "multp" [cr, P1], node "pair" [node "multp" [isk, node "multp" [cr, P1]],
        node "plus" [node "multp" [isk, node "multp" [cr, P1]], node "multp" [node "multp" [cr, isk], Q2]]]]],
      node "pk" [k]]).Publishable tr := by
  obtain ⟨jC, hjC⟩ := hC
  have hcr' := pub_of_label hcr.1 hcr.2
  have hiskI := hisk.1
  -- the credential is invariant
  have hmi : (node "pair" [pub "creI", node "pair" [node "multp" [cr, P1], node "pair" [node "multp" [isk, node "multp" [cr, P1]],
      node "plus" [node "multp" [isk, node "multp" [cr, P1]], node "multp" [node "multp" [cr, isk], Q2]]]]]).Invariant tr := by
    pubs
  -- it is corrupt once the issuer's key is
  have hmc : ∀ trL : ExecTrace, (iskL I).IsCorrupt trL →
      ((node "pair" [pub "creI", node "pair" [node "multp" [cr, P1], node "pair" [node "multp" [isk, node "multp" [cr, P1]],
        node "plus" [node "multp" [isk, node "multp" [cr, P1]], node "multp" [node "multp" [cr, isk], Q2]]]]]).label tr).IsCorrupt trL := by
    intro trL hc
    have hic : (isk.label tr).IsCorrupt trL := by rw [hisk.2.1]; exact hc
    have hcc : (cr.label tr).IsCorrupt trL := by rw [hcr.2]; exact Label.isCorrupt_pub _
    corrs
  have hwf := Bytes.wellFormed_of_invariant _ _ hek.1
  rcases hek.2.2 with hu | hkc
  · -- under the platform's endorsement key: honest
    refine aenc_publishable hmi hek.1 hwf (.inl ⟨?_, ?_, ?_⟩)
    · rw [hek.2.1]
      intro trL hL hc
      exact hmc trL (.inr ⟨⟨PS, hc⟩, ⟨jC, actionAt_later hL hjC⟩⟩)
    · intro x hx
      simp only [tuple, hpair, hH1, node_eq_node, List.cons.injEq, pub_eq_pub] at hx
      exact absurd hx.2.1 (by decide)
    · intro PS' hu' cre hcre
      rw [hu] at hu'
      obtain rfl := ekU_inj hu'
      simp only [tuple, hpair, hH1, node_eq_node, List.cons.injEq, true_and, and_true] at hcre
      subst hcre
      exact ⟨I, isk, node "multp" [cr, P1], node "plus" [node "multp" [isk, node "multp" [cr, P1]],
        node "multp" [node "multp" [cr, isk], Q2]], Bytes.wellFormed_of_invariant _ _ hisk.1,
        hisk.2.2, hisk.2.1, by simp [tuple, hpair, hmultp], hR, ⟨jC, hjC⟩⟩
  · -- a revealed endorsement key: the issuer's key is corrupt, so the credential is publishable
    refine aenc_publishable hmi hek.1 hwf (.inr ⟨hmi, ?_⟩)
    intro trL hL _
    have hc := hkc trL hL (Label.isCorrupt_pub _)
    rw [hek.2.1] at hc
    exact hmc trL (.inr ⟨⟨PS, hc⟩, ⟨jC, actionAt_later hL hjC⟩⟩)

theorem issuer_join_two_ok : RuleInv ISSUER_JOIN_TWO pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h0 := prem_at hprems 0 (by simp [ISSUER_JOIN_TWO])
  simp only [ISSUER_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  have h1 := prem_at hprems 1 (by simp [ISSUER_JOIN_TWO])
  simp only [ISSUER_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  have h2 := prem_at hprems 2 (by simp [ISSUER_JOIN_TWO])
  simp only [ISSUER_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h2
  have h4 := prem_at hprems 4 (by simp [ISSUER_JOIN_TWO])
  simp only [ISSUER_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h4
  have h5 := prem_at hprems 5 (by simp [ISSUER_JOIN_TWO])
  simp only [ISSUER_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h5
  simp only [Prem.fact, stateInv_user, stateInv_In] at h0 h1 h2 h4 h5
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, ISSUER_JOIN_TWO], fun tr' hle _ hlog => ⟨by simp [ISSUER_JOIN_TWO], ?_⟩⟩
  obtain ⟨jR, hall⟩ := actionsAt_of_logged hlog
  have hle' := Trace.erase.mono _ _ hle
  obtain ⟨jC, hjC⟩ := h1
  have hCr := lift3 hle (hfr 0 (by decide))
  have hP1 := Bytes.Publishable.mono_fast _ _ _ hle h4
  have hm0 := Bytes.Publishable.mono_fast _ _ _ hle h0
  simp only [tuple, hpair, hH1] at hm0
  obtain ⟨-, hm0⟩ := pair_pub hm0
  obtain ⟨hQ2, -⟩ := pair_pub hm0
  obtain ⟨k, hk, hek⟩ := h5
  intro o ho
  simp only [ISSUER_JOIN_TWO, List.mem_singleton] at ho
  subst ho
  rw [hk]
  simp only [ISSUER_JOIN_TWO.cre, ISSUER_JOIN_TWO.A, ISSUER_JOIN_TWO.B, ISSUER_JOIN_TWO.C, tuple, hpair, hH1, hmultp, hplus, hpk, haenc]
  refine cred_pub (lift3 hle hek) (lift3 hle h2) ⟨hCr.1, hCr.2.1⟩ hP1 hQ2 ⟨jC, actionAt_later hle' hjC⟩ ⟨jR, hall _ ?_⟩
  simp [ISSUER_JOIN_TWO, ISSUER_JOIN_TWO.A, ISSUER_JOIN_TWO.B, ISSUER_JOIN_TWO.C, tuple, hpair, hmultp, hplus]⟩

theorem as_join_three_ok : RuleInv AS_JOIN_THREE pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_at hprems 0 (by simp [AS_JOIN_THREE])
  simp only [AS_JOIN_THREE, List.getElem_cons_zero, List.getElem_cons_succ] at h
  simp only [Prem.fact, stateInv_In] at h
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, AS_JOIN_THREE], fun tr' hle _ _ => ⟨?_, by simp [AS_JOIN_THREE]⟩⟩
  have h' := Bytes.Publishable.mono_fast _ _ _ hle h
  rule_concs AS_JOIN_THREE
  exact ⟨h'.1, .inl h'⟩⟩

theorem ps_join_two_ok : RuleInv PS_JOIN_TWO pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [PS_JOIN_TWO])
  simp only [PS_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  have h1 := prem_at hprems 1 (by simp [PS_JOIN_TWO])
  simp only [PS_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  have h2 := prem_at hprems 2 (by simp [PS_JOIN_TWO])
  simp only [PS_JOIN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h2
  simp only [Prem.fact, stateInv_user] at h0 h1 h2
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, PS_JOIN_TWO], fun tr' hle _ _ => ⟨?_, by simp [PS_JOIN_TWO]⟩⟩
  have hp := chan_pub h0 (by
    intro y hy
    simp only [PS_JOIN_TWO.creI, PS_JOIN_TWO.pk_ek, tuple, hpair, hH1, hpk, haenc] at hy
    exact aenc_ne_pair hy)
  have hp' := Bytes.Publishable.mono_fast _ _ _ hle hp
  have hek := lift3 hle h1
  have hi := hp'.1
  have ht := Bytes.Publishable.mono_fast _ _ _ hle h2
  simp only [PS_JOIN_TWO.creI, PS_JOIN_TWO.pk_ek, tuple, hpair, hH1, hpk, haenc] at hi
  have hm := node_args_inv hi (node "pair" [pub "creI", node "pair" [σ.A, node "pair" [σ.B, σ.C]]]) (by simp)
  have hcre := node_args_inv hm (node "pair" [σ.A, node "pair" [σ.B, σ.C]]) (by simp)
  have hA := node_args_inv hcre σ.A (by simp)
  have hBC := node_args_inv hcre (node "pair" [σ.B, σ.C]) (by simp)
  have hB := node_args_inv hBC σ.B (by simp)
  have hC := node_args_inv hBC σ.C (by simp)
  rule_concs PS_JOIN_TWO
  refine ⟨?_, .inr ⟨σ.A, σ.B, σ.C, _, rfl, σ.sk_ek, hek, ?_⟩⟩
  · simp only [PS_JOIN_TWO.cre, PS_JOIN_TWO.D, PS_JOIN_TWO.tsk, tuple, hpair, hH1, hmultp, hPRF] at ht ⊢
    pubs
  · simpa only [PS_JOIN_TWO.creI, PS_JOIN_TWO.pk_ek, tuple] using hp'⟩

/-! ### The credential check `verifyCre(A, B, C, D, ipk) = accept` -/

theorem haccept : accept() = node "accept" [] := TamarinDyLean.app_of_freeSym sig (by decide) _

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

/-- The left-hand side of the equation of `verifyCre`. -/
def verifyCreL : Semantics.EquationTerm := .app "verifyCre"
  [.app "multp" [.var 0, .var 1],
   .app "multp" [.var 2, .app "multp" [.var 0, .var 1]],
   .app "plus" [.app "multp" [.var 2, .app "multp" [.var 0, .var 1]],
     .app "multp" [.app "multp" [.var 0, .var 2], .app "multp" [.var 1, .app "PRF" [.var 3, .var 4, .var 5]]]],
   .app "multp" [.app "PRF" [.var 3, .var 4, .var 5], .app "multp" [.var 2, .app "multp" [.var 0, .var 1]]],
   .app "pk" [.var 2]]

/-- An equation with root `g` has the left-hand side `L`. -/
def rootIs (g : String) (L : Semantics.EquationTerm) (rr : Semantics.RRule) : Bool :=
  match rr.lhs with
  | .app h _ => h != g || Semantics.EquationTerm.beq rr.lhs L
  | .var _ => true

theorem verifyCre_root : sig.rules.all (rootIs "verifyCre" verifyCreL) = true := by decide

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

/-- **A passed credential check**: `verifyCre(A, B, C, D, ipk) = accept` only if `B = multp(isk, A)` and
    `ipk = pk(isk)` for some `isk`. -/
theorem verifyCre_accept {a1 a2 a3 a4 a5 : Bytes} (h : verifyCre(a1, a2, a3, a4, a5) = accept()) :
    ∃ isk, a2 = node "multp" [isk, a1] ∧ a5 = node "pk" [isk] := by
  rw [haccept] at h
  rcases app_cases "verifyCre" [a1, a2, a3, a4, a5] with ⟨he, -⟩ | ⟨rr, hr, hrw⟩
  · rw [he] at h; exact absurd (node_inj h).1 (by decide)
  · have hl := lhs_of_root verifyCre_root hr hrw
    rcases rr with ⟨lhs, rhs⟩
    simp only at hl
    subst hl
    obtain ⟨-, s, hargs, -⟩ := rewrite_sound hrw
    simp only [verifyCreL, instEquationTerms, instEquationTerm, List.cons.injEq] at hargs
    obtain ⟨rfl, rfl, -, -, rfl, -⟩ := hargs
    exact ⟨_, rfl, rfl⟩

/-- The credential part `B = multp(isk, A)` is publishable only if the issuer's key `isk` is corrupt. -/
theorem B_corrupt {tr : ProofTrace} {isk A : Bytes} (h : (node "multp" [isk, A]).Publishable tr) :
    (isk.label tr).IsCorrupt tr.erase := by
  have := h.2
  rw [multp_label] at this
  exact corrupt_of_canFlow this

/-- **The commit**: given the credential that `AS_JOIN_FOUR` received from `PS` and the issuer's public key,
    a passed check `verifyCre(A, B, C, D, ipk) = accept` gives `CommitOK`. -/
theorem commit_ok {tr : ProofTrace} {I PS A B C D ipk : Bytes}
    (h0 : chanInv PS ⟪pub "cre", ⟪A, B, C, D⟫⟫ tr) (h1 : ∃ k, ipk = pk(k) ∧ iskInv I k tr)
    (hv : verifyCre(A, B, C, D, ipk) = accept()) : CommitOK I PS ⟪pub "creI", A, B, C⟫ tr := by
  obtain ⟨isk, hB, hipk⟩ := verifyCre_accept hv
  obtain ⟨k, hk, hki⟩ := h1
  rw [hk, hpk] at hipk
  obtain rfl : k = isk := by simpa using (node_inj hipk).2
  subst hB
  -- a corrupt issuer's key
  have hcorr : (k.label tr).IsCorrupt tr.erase → CommitOK I PS ⟪pub "creI", A, node "multp" [k, A], C⟫ tr :=
    fun h => .inr (.inl (by rw [hki.2.1] at h; exact h))
  rcases h0.2 with hpub | ⟨A', B', C', D', hx, sk, hsk, haenc⟩
  · -- a publishable credential: its `B` is publishable
    simp only [tuple, hpair, hH1] at hpub
    obtain ⟨-, hpub⟩ := pair_pub hpub
    obtain ⟨-, hpub⟩ := pair_pub hpub
    obtain ⟨hB, -⟩ := pair_pub hpub
    exact hcorr (B_corrupt hB)
  · simp only [tuple, hpair, hH1, node_eq_node, List.cons.injEq, true_and, and_true] at hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
    simp only [tuple, hpair, hH1, hpk, haenc] at haenc
    obtain ⟨-, henc⟩ := aenc_inv haenc
    rcases henc with ⟨-, hp⟩ | hmp
    · rcases hsk.2.2 with hu | hskc
      · -- an honest credential: its issuer `I'` logged `Running` and `Create`
        have hp' : AppPreds.encPred (sk.usage tr) (node "pair" [pub "creI", node "pair" [A, node "pair" [node "multp" [k, A], C]]]) tr := hp
        obtain ⟨I', isk', A'', C'', -, hu', -, hcre, ⟨j, hj⟩, ⟨j', hj'⟩⟩ :=
          hp'.2 PS hu (node "pair" [A, node "pair" [node "multp" [k, A], C]]) (by simp [tuple, hpair])
        simp only [tuple, hpair, hH1, hmultp, node_eq_node, List.cons.injEq, true_and, and_true] at hcre
        obtain ⟨h1, ⟨h2, -⟩, h3⟩ := hcre
        subst h1; subst h2; subst h3
        have hn : ⟪pub "creI", A, node "multp" [k, A], C⟫ =
            node "pair" [pub "creI", node "pair" [A, node "pair" [node "multp" [k, A], C]]] := by simp [tuple, hpair]
        rcases hu' with hu' | hc'
        · rcases hki.2.2 with hu2 | hc2
          · obtain rfl := iskU_inj (hu'.symm.trans hu2)
            exact .inl ⟨⟨j, by rw [hn]; exact hj⟩, ⟨j', hj'⟩⟩
          · exact hcorr (corrupt_of_canFlow hc2)
        · exact hcorr (corrupt_of_canFlow hc')
      · -- `PS`'s endorsement key is corrupt
        exact .inr (.inr (by rw [hsk.2.1] at hskc; exact corrupt_of_canFlow hskc))
    · -- the attacker made the credential: its `B` is publishable
      obtain ⟨-, hmp⟩ := pair_pub hmp
      obtain ⟨-, hmp⟩ := pair_pub hmp
      obtain ⟨hB, -⟩ := pair_pub hmp
      exact hcorr (B_corrupt hB)

theorem as_join_four_ok : RuleInv AS_JOIN_FOUR pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [AS_JOIN_FOUR])
  simp only [AS_JOIN_FOUR, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  have h1 := prem_at hprems 1 (by simp [AS_JOIN_FOUR])
  simp only [AS_JOIN_FOUR, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  simp only [Prem.fact, stateInv_user] at h0 h1
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [AS_JOIN_FOUR]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [AS_JOIN_FOUR, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨fun heq => commit_ok h0 h1 (heq _ _ (by simp [AS_JOIN_FOUR])), by simp [AS_JOIN_FOUR],
      by simp [AS_JOIN_FOUR]⟩
  · have hi := Bytes.Invariant.mono_fast _ _ _ hle h0.1
    rule_concs AS_JOIN_FOUR
    simp only [AS_JOIN_FOUR.cre, tuple, hpair, hH1] at hi ⊢
    exact node_args_inv hi _ (by simp)⟩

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

theorem as_sign_one_ok : RuleInv AS_SIGN_ONE pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h0 := prem_at hprems 0 (by simp [AS_SIGN_ONE])
  simp only [AS_SIGN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  have h1 := prem_at hprems 1 (by simp [AS_SIGN_ONE])
  simp only [AS_SIGN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  have h2 := prem_at hprems 2 (by simp [AS_SIGN_ONE])
  simp only [AS_SIGN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h2
  simp only [Prem.fact, stateInv_user, stateInv_In] at h0 h1 h2
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, AS_SIGN_ONE], fun tr' hle _ _ => ⟨?_, by simp [AS_SIGN_ONE]⟩⟩
  have hfrP : ∀ i (hi : i < AS_SIGN_ONE.nFresh), fr[i].Publishable tr' := fun i hi =>
    pub_of_label (lift3 hle (hfr i hi)).1 (lift3 hle (hfr i hi)).2.1
  have hbsn := Bytes.Publishable.mono_fast _ _ _ hle h1
  have hm := Bytes.Publishable.mono_fast _ _ _ hle h0
  simp only [AS_SIGN_ONE.msg, tuple, hpair, hH1] at hm
  obtain ⟨-, hm⟩ := pair_pub hm
  obtain ⟨hnv, hmm⟩ := pair_pub hm
  have hc := Bytes.Invariant.mono_fast _ _ _ hle h2
  simp only [AS_SIGN_ONE.cre, tuple, hpair, hH1] at hc
  have hA := node_args_inv hc σ.A (by simp)
  have hc2 := node_args_inv hc (node "pair" [σ.B, node "pair" [σ.C, σ.D]]) (by simp)
  have hB := node_args_inv hc2 σ.B (by simp)
  have hc3 := node_args_inv hc2 (node "pair" [σ.C, σ.D]) (by simp)
  have hC := node_args_inv hc3 σ.C (by simp)
  have hD := node_args_inv hc3 σ.D (by simp)
  rule_concs AS_SIGN_ONE
  · refine ⟨?_, .inl ?_⟩
    all_goals
      simp only [AS_SIGN_ONE.PSSign, AS_SIGN_ONE.J, AS_SIGN_ONE.c, AS_SIGN_ONE.R, AS_SIGN_ONE.S, AS_SIGN_ONE.T, AS_SIGN_ONE.W,
        tuple, hpair, hH1, hmultp, hH3]
      pubs
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [AS_SIGN_ONE.R, AS_SIGN_ONE.S, AS_SIGN_ONE.T, AS_SIGN_ONE.W, hmultp] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals pubs⟩

/-- A message `<~sid, …>` on the secure channel is publishable (`~sid` is no public name). -/
theorem sid_pub {tr : ProofTrace} {a sid y : Bytes} (hsid : isFresh sid = true) (h : chanInv a ⟪sid, y⟫ tr) :
    (node "pair" [sid, y]).Publishable tr := by
  have := chan_pub h (by
    intro z hz
    simp only [tuple, hpair, hH1, node_eq_node, List.cons.injEq] at hz
    rw [hz.2.1] at hsid
    simp [isFresh, pub, bytes_disjoint.rnd_lit] at hsid)
  simpa [tuple, hpair] using this

theorem ps_sign_one_ok : RuleInv PS_SIGN_ONE pubL := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have h0 := prem_at hprems 0 (by simp [PS_SIGN_ONE])
  simp only [PS_SIGN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  have h3 := prem_at hprems 1 (by simp [PS_SIGN_ONE])
  simp only [PS_SIGN_ONE, List.getElem_cons_zero, List.getElem_cons_succ] at h3
  simp only [Prem.fact, stateInv_user] at h0 h3
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, PS_SIGN_ONE], fun tr' hle _ _ => ⟨?_, by simp [PS_SIGN_ONE]⟩⟩
  have hsid : isFresh σ.sid = true := by simp only [PS_SIGN_ONE] at hwf; exact hwf.2.2.1
  have hm := Bytes.Publishable.mono_fast _ _ _ hle (sid_pub hsid h0)
  have ht := Bytes.Publishable.mono_fast _ _ _ hle h3
  have hN := lift3 hle (hfr 0 (by decide))
  have hR := lift3 hle (hfr 1 (by decide))
  have hN' := pub_of_label hN.1 hN.2.1
  have hR' := pub_of_label hR.1 hR.2.1
  simp only [PS_SIGN_ONE.PSSign, PS_SIGN_ONE.J, PS_SIGN_ONE.c, PS_SIGN_ONE.tsk, tuple, hpair, hH1, hH3, hPRF] at hm ht
  obtain ⟨hsid', hm⟩ := pair_pub hm
  obtain ⟨-, hm⟩ := pair_pub hm
  obtain ⟨hc, hm⟩ := pair_pub hm
  obtain ⟨hJ, hm⟩ := pair_pub hm
  obtain ⟨hS, hm⟩ := pair_pub hm
  obtain ⟨hmm, hbsn⟩ := pair_pub hm
  rule_concs PS_SIGN_ONE
  refine ⟨?_, .inl ?_⟩
  all_goals
    simp only [PS_SIGN_ONE.PSResp, PS_SIGN_ONE.K, PS_SIGN_ONE.h, PS_SIGN_ONE.s, PS_SIGN_ONE.R1, PS_SIGN_ONE.R2,
      PS_SIGN_ONE.c, PS_SIGN_ONE.tsk, tuple, hpair, hH1, hmultp, hH3, hH4, hsf, hPRF]
    pubs⟩

theorem as_sign_two_ok : RuleInv AS_SIGN_TWO pubL := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [AS_SIGN_TWO])
  simp only [AS_SIGN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  have h1 := prem_at hprems 1 (by simp [AS_SIGN_TWO])
  simp only [AS_SIGN_TWO, List.getElem_cons_zero, List.getElem_cons_succ] at h1
  simp only [Prem.fact, stateInv_user] at h0 h1
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv, AS_SIGN_TWO], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs AS_SIGN_TWO
    trivial
  have hsid : isFresh σ.sid = true := by simp only [AS_SIGN_TWO] at hwf; exact hwf.2.2.1
  have hm := Bytes.Publishable.mono_fast _ _ _ hle (sid_pub hsid h0)
  simp only [AS_SIGN_TWO.PSResp, AS_SIGN_TWO.J, AS_SIGN_TWO.s, tuple, hpair, hH1, hsf] at hm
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
  simp only [AS_SIGN_TWO.sigma, AS_SIGN_TWO.J, AS_SIGN_TWO.s, tuple, hpair, hH1, hsf]
  pubs⟩

/-- A rule without conclusions and outputs, whose actions have trivial invariants. -/
theorem noout_ok (r : Rule Fact Action) (hc : ∀ σ fr, r.concs σ fr = []) (ho : ∀ σ fr, r.outs σ fr = [])
    (ha : ∀ σ fr tr, ∀ a ∈ r.actions σ fr, ActInv.inv a ((r.actions σ fr).map LAction.user) tr) :
    RuleInv r pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by rw [eventInv_mkInstance]; exact ha σ fr tr, fun tr' _ _ _ => ⟨by simp [hc], by simp [ho]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOut_ok⟩
  · exact ⟨_, chanIn_ok⟩
  · exact ⟨_, issuer_setup_ok⟩
  · exact ⟨_, issuer_key_reveal_ok⟩
  · exact ⟨_, platform_corrupt_ok⟩
  · exact ⟨_, reveal_tsk_ok⟩
  · exact ⟨_, platform_setup_ok⟩
  · exact ⟨_, issuer_join_one_ok⟩
  · exact ⟨_, as_join_one_ok⟩
  · exact ⟨_, ps_join_one_ok⟩
  · exact ⟨_, as_join_two_ok⟩
  · exact ⟨_, issuer_join_two_ok⟩
  · exact ⟨_, as_join_three_ok⟩
  · exact ⟨_, ps_join_two_ok⟩
  · exact ⟨_, as_join_four_ok⟩
  · exact ⟨_, verifier_sign_one_ok⟩
  · exact ⟨_, as_sign_one_ok⟩
  · exact ⟨_, ps_sign_one_ok⟩
  · exact ⟨_, as_sign_two_ok⟩
  all_goals exact ⟨_, noout_ok _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ a ha => by
    cases a <;> first | trivial | (simp [VERIFIER_VERIFY_ONE_WITH_STATE, VERIFIER_VERIFY_ONE_NO_STATE, LINK,
      DEANONYMISE] at ha))⟩

/-! ## The lemmas -/

/-- The invariant of an action logged at `i`, with its siblings. -/
theorem act_inv {trP : ProofTrace} (hinv : trP.Invariant) {i : Nat} {a : Action}
    (h : ActionAt trP.erase i (LAction.user a)) :
    ∃ ri : RuleInstance Action, trP.erase.EventLoggedAt ri i ∧ LAction.user a ∈ ri.actions ∧
      ActInv.inv a ri.actions (trP.prefix i) := by
  obtain ⟨ri, hri, hmem⟩ := h
  exact ⟨ri, hri, hmem, Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem⟩

/-- **A `Commit(I, PS, n)`** in a trace that satisfies the restrictions: `Running(PS, I, n)` and
    `Create(I)` were logged, or the issuer's key or `PS`'s endorsement key is corrupt; `I` and `PS` are
    `Honest` at the commit. -/
theorem commit_trace {tr : ExecTrace} (hr : tr.Reachable transition) (hres : Restrictions tr)
    {I PS n : Bytes} {i : Nat} (hi : ActionAt tr i (LAction.user (Action.Commit I PS n))) :
    (((∃ j, ActionAt tr j (LAction.user (Action.Running PS I n))) ∧
      ∃ j, ActionAt tr j (LAction.user (Action.Create I))) ∨ (iskL I).IsCorrupt tr ∨ (ekL PS).IsCorrupt tr) ∧
    ActionAt tr i (LAction.user (Action.Honest I)) ∧ ActionAt tr i (LAction.user (Action.Honest PS)) := by
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri, hri, -, hact, hI, hPS⟩ := act_inv hinv hi
  have heq : ∀ x y, LAction.user (Action.Eq x y) ∈ ri.actions → x = y :=
    fun x y hm => hres.2.2.2.1 i x y ⟨ri, hri, hm⟩
  refine ⟨?_, ⟨ri, hri, hI⟩, ⟨ri, hri, hPS⟩⟩
  have hle := Trace.erase.mono _ _ (Trace.prefix_le trP i)
  rcases hact heq with ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ | hc | hc
  · rw [Trace.erase_prefix] at hj hj'
    exact .inl ⟨⟨j, (actionAt_prefix hj).2⟩, ⟨j', (actionAt_prefix hj').2⟩⟩
  · exact .inr (.inl ((iskL I).isCorrupt_mono _ _ hle hc))
  · exact .inr (.inr ((ekL PS).isCorrupt_mono _ _ hle hc))

theorem aliveness_proof : aliveness := by
  intro tr hr _ hres a b n i hi
  try simp only [or_assoc]
  obtain ⟨h, hI, hPS⟩ := commit_trace hr hres hi
  rcases h with ⟨-, hc⟩ | (⟨r, hr'⟩ | ⟨-, hc⟩) | ⟨r, hr'⟩
  · exact .inl hc
  · exact .inr (.inl ⟨a, r, hr', hI⟩)
  · exact .inl hc
  · exact .inr (.inr (.inl ⟨b, r, hr', hPS⟩))

theorem weak_agreement_any_reveal_proof : weak_agreement_any_reveal := by
  intro tr hr _ hres a b n i hi
  try simp only [or_assoc]
  obtain ⟨h, -, -⟩ := commit_trace hr hres hi
  rcases h with ⟨⟨j, hj⟩, -⟩ | (⟨r, hr'⟩ | ⟨⟨C, r, hr'⟩, -⟩) | ⟨r, hr'⟩
  · exact .inl ⟨n, j, hj⟩
  · exact .inr (.inl ⟨a, r, hr'⟩)
  · exact .inr (.inr (.inl ⟨C, r, hr'⟩))
  · exact .inr (.inr (.inl ⟨b, r, hr'⟩))

theorem ni_agreement_any_reveal_proof : ni_agreement_any_reveal := by
  intro tr hr _ hres a b n i hi
  try simp only [or_assoc]
  obtain ⟨h, -, -⟩ := commit_trace hr hres hi
  rcases h with ⟨⟨j, hj⟩, -⟩ | (⟨r, hr'⟩ | ⟨⟨C, r, hr'⟩, -⟩) | ⟨r, hr'⟩
  · exact .inl ⟨j, hj⟩
  · exact .inr (.inl ⟨a, r, hr'⟩)
  · exact .inr (.inr (.inl ⟨C, r, hr'⟩))
  · exact .inr (.inr (.inl ⟨b, r, hr'⟩))

end Auth

end ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY

/-
  Design document §14 item 34 (D213): the lemmas `Client_Auth_Both_Responds_Or_Either_Revealed` and
  `Client_Auth_Both_Responds_Or_Both_Revealed_Or_Communication_Compromised` of
  `examples/regression/trace/issue216.spthy` (threshold decryption: `comb(pdec(c, x), pdec(c, y)) =
  dec(c, plus(x, y))`, with the derived rule `comb(pdec(enc(m, pk(plus(x, y))), x), pdec(…, y)) = m`, D143),
  proven with Bob DyLean's methodology, without hypotheses.

  Labels: `enc` has the role `penc` (from `dec(enc(m, pk(sk)), sk) = m`); a share `pdec(c, k)` has the role
  `macR` (public; its invariant asks the MAC predicate of `k`, or a publishable `k`); a stuck `dec(c, k)` has
  the role `kdf` with the public label (public; nothing is extracted from it). The authenticator's key `~x` is
  corrupt once `LtkRevealA(A, S)` is logged, the sibling's `~y` once `LtkRevealAs(As, S)` is. The server's
  nonce `~n` (under `pk(plus(x, y))` of `!Pk(S, A, As, …)`) is corrupt once
  `(Authenticator(A, t) | LtkRevealA(A, S)) & (Sibling(As, t) | LtkRevealAs(As, S))` and
  `(Authenticator(A, t) & Sibling(As, t)) | (LtkRevealA(A, S) & LtkRevealAs(As, S)) | ReadSecret(As, _)` are
  logged, for `t = enc(~n, pk)`. The MAC predicate of a share's key `y`: `y` is a sibling `As`'s key, and
  `Sibling(As, c)` and `ReadSecret(As, pdec(c, y))` are logged. The encryption predicate of `plus(x, y)`: `x`
  and `y` are the keys of a registration, and the message has the nonce's label for its names.

  The combination equations are not covered by a label rule; the theory proves that they keep
  publishability (`TamarinDyLean/ProtocolProofs/DeepEqs.lean`, `App.attackerPublishable_obl`): combining two publishable
  shares of `enc(m, pk(plus(x, y)))` gives `m` only if both keys are publishable, or the authenticator's key is
  and the sibling's share was read (`ReadSecret`). The authenticator's output `comb(pdec(t, x), pdec(t, y))`
  is the nonce once `Authenticator` is logged, after the sibling's `Sibling`.

  `Server_2` received the nonce: it was publishable, so its label was corrupt before `Auth`.
-/
import Distribution.examples.regression.trace.issue216.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DeepEqs

open DY Tamarin
open Tamarin.Notation

namespace CTA

#tamarin_proof_traces roles [("dec", .kdf), ("pdec", .macR)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels and predicates -/

/-- The authenticator's key: corrupt once `LtkRevealA(A, S)` is logged. -/
def xL (A S : Bytes) : Label where
  IsCorrupt tr := ∃ r, ActionAt tr r (LAction.user (Action.LtkRevealA A S))
  isCorrupt_mono _ _ hle := fun ⟨r, h⟩ => ⟨r, actionAt_later hle h⟩

/-- The sibling's key: corrupt once `LtkRevealAs(As, S)` is logged. -/
def yL (As S : Bytes) : Label where
  IsCorrupt tr := ∃ r, ActionAt tr r (LAction.user (Action.LtkRevealAs As S))
  isCorrupt_mono _ _ hle := fun ⟨r, h⟩ => ⟨r, actionAt_later hle h⟩

/-- An action is logged. -/
def Logged (tr : ExecTrace) (a : Action) : Prop := ∃ j, ActionAt tr j (LAction.user a)

theorem Logged.later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {a : Action} (h : Logged tr1 a) : Logged tr2 a :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- What the server's nonce in the challenge `t` for `(S, A, As)` needs to be corrupt. -/
def NonceC (S A As t : Bytes) (tr : ExecTrace) : Prop :=
  ((Logged tr (.Authenticator A t) ∨ Logged tr (.LtkRevealA A S)) ∧
    (Logged tr (.Sibling As t) ∨ Logged tr (.LtkRevealAs As S))) ∧
  ((Logged tr (.Authenticator A t) ∧ Logged tr (.Sibling As t)) ∨
    (Logged tr (.LtkRevealA A S) ∧ Logged tr (.LtkRevealAs As S)) ∨ ∃ s, Logged tr (.ReadSecret As s))

/-- The server's nonce. -/
def nL (S A As t : Bytes) : Label where
  IsCorrupt tr := NonceC S A As t tr
  isCorrupt_mono _ _ hle := fun ⟨⟨h1, h2⟩, h3⟩ =>
    ⟨⟨h1.imp (Logged.later hle) (Logged.later hle), h2.imp (Logged.later hle) (Logged.later hle)⟩,
     h3.imp (fun ⟨a, b⟩ => ⟨a.later hle, b.later hle⟩)
       (Or.imp (fun ⟨a, b⟩ => ⟨a.later hle, b.later hle⟩) (fun ⟨s, h⟩ => ⟨s, h.later hle⟩))⟩

/-- The key `plus(x, y)` of a registration of `(S, A, As)`, and a message with the label of the nonce
    under it. -/
def NonceOK [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (k m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ S A As x y, k = plus(x, y) ∧ x.WellFormed tr ∧ y.WellFormed tr ∧ x.label tr = xL A S ∧
    y.label tr = yL As S ∧ m.label tr = nL S A As enc(m, pk(k))

/-- An honest share `pdec(c, y)`: `y` is a sibling's key, which computed it (`Sibling`) and whose secret
    channel was read (`ReadSecret`). -/
def ShareOK [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (y c : Bytes) (tr : ProofTrace) : Prop :=
  ∃ As S, y.WellFormed tr ∧ y.label tr = yL As S ∧ Logged tr.erase (.Sibling As c) ∧
    Logged tr.erase (.ReadSecret As pdec(c, y))

instance preds : AppPreds where
  encPred _ _ _ := False
  encPredK k _ m tr := NonceOK k m tr
  signPred _ _ _ := True
  commit _ := False
  hashPred _ _ := False
  macPred k m tr := ShareOK k m tr
  kdfLabel _ _ := Label.pub

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ k m tr1 tr2 _ _ hle h
    obtain ⟨As, S, hwf, hl, h1, h2⟩ := h
    have hle' := Trace.erase.mono _ _ hle
    exact ⟨As, S, Bytes.WellFormed.mono k tr1 tr2 hle hwf, by rw [← Bytes.label.mono k tr1 tr2 hle hwf]; exact hl,
      h1.later hle', h2.later hle'⟩
  encPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ hm hle h
    obtain ⟨S, A, As, x, y, hk, hx, hy, hlx, hly, hlm⟩ := h
    exact ⟨S, A, As, x, y, hk, Bytes.WellFormed.mono x tr1 tr2 hle hx, Bytes.WellFormed.mono y tr1 tr2 hle hy,
      by rw [← Bytes.label.mono x tr1 tr2 hle hx]; exact hlx, by rw [← Bytes.label.mono y tr1 tr2 hle hy]; exact hly,
      by rw [← Bytes.label.mono m tr1 tr2 hle hm]; exact hlm⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A key with its label. -/
def keyInv (k : Bytes) (L : Label) (tr : ProofTrace) : Prop := k.Invariant tr ∧ k.label tr = L

theorem keyInv_later {k : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyInv k L tr1) :
    keyInv k L tr2 :=
  ⟨Bytes.Invariant.mono_fast k tr1 tr2 hle h.1,
    by rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant k tr1 h.1)]; exact h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Pk S A As p => ∃ x y, p = pk(plus(x, y)) ∧ keyInv x (xL A S) tr ∧ keyInv y (yL As S) tr
    | .LtkAuth A S x => keyInv x (xL A S) tr
    | .LtkSib As S y => keyInv y (yL As S) tr
    | .Secret As sh => ∃ c y S, sh = pdec(c, y) ∧ c.Publishable tr ∧ keyInv y (yL As S) tr ∧
        Logged tr.erase (.Sibling As c)
    | .Server_1 p n => ∃ S A As x y, p = pk(plus(x, y)) ∧ keyInv x (xL A S) tr ∧ keyInv y (yL As S) tr ∧
        n.Invariant tr ∧ n.label tr = nL S A As enc(n, p)
    | .Authenticator_1 _ c => c.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    have hle' := Trace.erase.mono _ _ hle
    cases f with
    | Pk S A As p => obtain ⟨x, y, hp, hx, hy⟩ := h; exact ⟨x, y, hp, keyInv_later hle hx, keyInv_later hle hy⟩
    | LtkAuth A S x => exact keyInv_later hle h
    | LtkSib As S y => exact keyInv_later hle h
    | Secret As sh =>
      obtain ⟨c, y, S, hs, hc, hy, hl⟩ := h
      exact ⟨c, y, S, hs, Bytes.Publishable.mono_fast c tr1 tr2 hle hc, keyInv_later hle hy, hl.later hle'⟩
    | Server_1 p n =>
      obtain ⟨S, A, As, x, y, hp, hx, hy, hn, hln⟩ := h
      exact ⟨S, A, As, x, y, hp, keyInv_later hle hx, keyInv_later hle hy, Bytes.Invariant.mono_fast n tr1 tr2 hle hn,
        by rw [← Bytes.label.mono n tr1 tr2 hle (Bytes.wellFormed_of_invariant n tr1 hn)]; exact hln⟩
    | Authenticator_1 _ c => exact Bytes.Publishable.mono_fast c tr1 tr2 hle h

instance actInv : ActInv Action where
  inv _ _ _ := True

/-! ## Labels told apart by a trace of one step -/

/-- The entries of a trace of one step that logs `a`. -/
def evalEntries (a : Action) : List (Entry Fact Action) := [Entry.ev (mkInstance "r" [a] ([] : List (Prem Fact)) [])]

/-- The trace of one step that logs `a`. -/
def evalTrace (a : Action) : ExecTrace := build (evalEntries a)

theorem evalTrace_self (a : Action) : ActionAt (evalTrace a) 0 (LAction.user a) :=
  (actionAt_build trace_disjoint (evalEntries a) 0 _).2 ⟨_, rfl, by simp [mkInstance]⟩

theorem evalTrace_only {a b : Action} {j : Nat} (h : ActionAt (evalTrace a) j (LAction.user b)) : b = a := by
  obtain ⟨ri, hri, hm⟩ := (actionAt_build trace_disjoint (evalEntries a) j _).1 h
  match j, hri with
  | 0, hri =>
    simp only [evalEntries, List.getElem?_cons_zero, Option.some.injEq, Entry.ev.injEq] at hri
    subst hri
    simpa [mkInstance] using hm

theorem xL_inj {A S A' S' : Bytes} (h : xL A S = xL A' S') : A = A' ∧ S = S' := by
  have := congrArg (fun L : Label => L.IsCorrupt (evalTrace (.LtkRevealA A S))) h
  simp only [xL] at this
  obtain ⟨r, hr⟩ := this ▸ (⟨0, evalTrace_self _⟩ : ∃ r, ActionAt (evalTrace (.LtkRevealA A S)) r _)
  have := evalTrace_only hr
  simp only [Action.LtkRevealA.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem yL_inj {A S A' S' : Bytes} (h : yL A S = yL A' S') : A = A' ∧ S = S' := by
  have := congrArg (fun L : Label => L.IsCorrupt (evalTrace (.LtkRevealAs A S))) h
  simp only [yL] at this
  obtain ⟨r, hr⟩ := this ▸ (⟨0, evalTrace_self _⟩ : ∃ r, ActionAt (evalTrace (.LtkRevealAs A S)) r _)
  have := evalTrace_only hr
  simp only [Action.LtkRevealAs.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem xL_ne_yL {A S B S' : Bytes} (h : xL A S = yL B S') : False := by
  have := congrArg (fun L : Label => L.IsCorrupt (evalTrace (.LtkRevealA A S))) h
  simp only [xL, yL] at this
  obtain ⟨r, hr⟩ := this ▸ (⟨0, evalTrace_self _⟩ : ∃ r, ActionAt (evalTrace (.LtkRevealA A S)) r _)
  cases evalTrace_only hr

theorem meet_ne_yL {A S As S2 B S' : Bytes} (h : (xL A S).meet ((yL As S2).meet Label.pub) = yL B S') : False := by
  have := congrArg (fun L : Label => L.IsCorrupt (evalTrace (.LtkRevealAs B S'))) h
  simp only [yL, Label.isCorrupt_meet, Label.isCorrupt_pub, and_true] at this
  obtain ⟨⟨r, hr⟩, -⟩ := this ▸ (⟨0, evalTrace_self _⟩ : ∃ r, ActionAt (evalTrace (.LtkRevealAs B S')) r _)
  cases evalTrace_only hr

/-! ## Terms -/

theorem hpk (a : Bytes) : pk(a) = node "pk" [a] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hplus (a b : Bytes) : plus(a, b) = node "plus" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem henc (a b : Bytes) : enc(a, b) = node "enc" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpdec (a b : Bytes) : pdec(a, b) = node "pdec" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem enc_role : AppRoles.role "enc" = some .penc := by decide
theorem pdec_role : AppRoles.role "pdec" = some .macR := by decide
theorem dec_role : AppRoles.role "dec" = some .kdf := by decide

theorem inv_of_pub {tr : ProofTrace} {x : Bytes} (h : x.Publishable tr) : x.Invariant tr := h.1

/-- `plus(x, y)` is invariant if `x` and `y` are. -/
theorem plus_inv {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (node "plus" [a, b]).Invariant tr :=
  (node_Invariant _ _ _).2 ⟨by simp [ha, hb], by rw [show shape "plus" [a, b] = .other from rfl]; trivial⟩

/-- The label of `plus(x, y)`. -/
theorem plus_label (a b : Bytes) (tr : ProofTrace) :
    (node "plus" [a, b]).label tr = (a.label tr).meet ((b.label tr).meet Label.pub) := by
  rw [node_label]
  rfl

/-- A share is public; it is publishable if its invariant holds. -/
theorem pdec_pub {tr : ProofTrace} {c k : Bytes} (hc : c.Invariant tr) (hk : k.Invariant tr)
    (h : ShareOK k c tr ∨ k.Publishable tr) : (node "pdec" [c, k]).Publishable tr := by
  have hr : "pdec" ∉ reserved := by decide
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hc, hk], ?_⟩, ?_⟩
  · rw [shape_role pdec_role hr]
    rcases h with h | h
    · exact .inl h
    · exact .inr h
  · rw [node_label]
    unfold labelRule
    simp only [show ¬ ("pdec" ∈ destructors ∨ "pdec" = "pk") by decide, ↓reduceIte, shape_role pdec_role hr]
    exact Label.canFlow_refl _ _

/-- A publishable share: its arguments are invariant, and it is honest or its key is publishable. -/
theorem pdec_inv {tr : ProofTrace} {c k : Bytes} (h : (node "pdec" [c, k]).Publishable tr) :
    c.Invariant tr ∧ k.Invariant tr ∧ (ShareOK k c tr ∨ k.Publishable tr) := by
  have hi := h.1
  rw [node_Invariant, shape_role pdec_role (by decide)] at hi
  exact ⟨hi.1 c (by simp), hi.1 k (by simp), hi.2⟩

/-- A stuck `dec(c, k)` is public; it is publishable if its arguments are invariant. -/
theorem dec_pub {tr : ProofTrace} {c k : Bytes} (hc : c.Invariant tr) (hk : k.Invariant tr) :
    (node "dec" [c, k]).Publishable tr := by
  have hr : "dec" ∉ reserved := by decide
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hc, hk], by rw [shape_role dec_role hr]; trivial⟩, ?_⟩
  rw [node_label]
  unfold labelRule
  simp only [show ¬ ("dec" ∈ destructors ∨ "dec" = "pk") by decide, ↓reduceIte, shape_role dec_role hr, roleShape]
  intro trL _ _
  rw [Label.isCorrupt_join]
  exact .inl (Label.isCorrupt_pub _)

/-- An encryption under `pk(k)`: its message is invariant, and it is honest or its message is publishable. -/
theorem enc_inv {tr : ProofTrace} {m k : Bytes} (h : (node "enc" [m, node "pk" [k]]).Invariant tr) :
    m.Invariant tr ∧ (encOk tr m k ∨ m.Publishable tr) := by
  rw [node_Invariant, shape_role enc_role (by decide)] at h
  simp only [roleShape, invExtra, pkKey?_node] at h
  exact ⟨h.1 m (by simp), h.2.1.2⟩

/-- An encryption under `pk(k)` is publishable if it is honest or its message is publishable. -/
theorem enc_pub {tr : ProofTrace} {m k : Bytes} (hm : m.Invariant tr) (hk : k.Invariant tr)
    (h : encOk tr m k ∨ m.Publishable tr) : (node "enc" [m, node "pk" [k]]).Publishable tr := by
  have hr : "enc" ∉ reserved := by decide
  have hpk : (node "pk" [k]).Publishable tr := pk_publishable hk
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hm, hpk.1], ?_⟩, ?_⟩
  · rw [shape_role enc_role hr]
    simp only [roleShape, invExtra, pkKey?_node]
    exact ⟨⟨Bytes.wellFormed_of_invariant _ _ hk, h⟩, .inr hpk⟩
  · rw [node_label]
    unfold labelRule
    simp only [show ¬ ("enc" ∈ destructors ∨ "enc" = "pk") by decide, ↓reduceIte, shape_role enc_role hr]
    exact Label.canFlow_refl _ _

/-! ## The trace invariant, and the attacker-knowledge theorem -/

#combine +toplevel into Trace.Invariant, Trace.publishable_of_baseAttackerKnows from
  DY.Network, DY.Random,
  DY.PersistentGlobalState.State (Tamarin.LFact Fact),
  DY.ProtocolEvent (Tamarin.RuleInstance Action)

/-- The combinations of shares (`comb`, `transform`), which no label rule covers. -/
def keepS (r : Semantics.RRule) : Bool := !(r.root? == some "comb" || r.root? == some "transform")

/-- Without the combinations of shares, the theory's equations are the builtin pairing and
    `dec(enc(m, pk(sk)), sk) = m` (`enc` of role `penc`). -/
theorem sig_knownS : KnownEqs (((sig.keep keepS).keep keepDeep).keep keepB) :=
  KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

instance : DHDrop := ⟨fun tr _ => dhDropAt_default (fun _ => rfl) tr⟩

instance : BPDrop := ⟨fun _ _ => Or.inl rfl⟩

theorem blindSyms_eq : ((sig.keep keepS).keep keepDeep).blindSyms = [] := by decide

/-- The four combinations of shares (two derived rules, D143). -/
def rComb : Semantics.RRule := ⟨.app "comb" [.app "pdec" [.app "enc" [.var 0, .app "pk" [.app "plus" [.var 1, .var 2]]], .var 1],
  .app "pdec" [.app "enc" [.var 0, .app "pk" [.app "plus" [.var 1, .var 2]]], .var 2]], .var 0⟩
def rCombD : Semantics.RRule := ⟨.app "comb" [.app "pdec" [.var 0, .var 1], .app "pdec" [.var 0, .var 2]],
  .app "dec" [.var 0, .app "plus" [.var 1, .var 2]]⟩
def rTrans : Semantics.RRule := ⟨.app "transform" [.app "pdec" [.app "enc" [.var 0, .app "pk" [.var 1]], .var 1]], .var 0⟩
def rTransD : Semantics.RRule := ⟨.app "transform" [.app "pdec" [.var 0, .var 1]], .app "dec" [.var 0, .var 1]⟩

def beqR (r1 r2 : Semantics.RRule) : Bool := Semantics.EquationTerm.beq r1.lhs r2.lhs && Semantics.EquationTerm.beq r1.rhs r2.rhs

theorem eq_of_beqR {r1 r2 : Semantics.RRule} (h : beqR r1 r2 = true) : r1 = r2 := by
  rcases r1 with ⟨l1, r1⟩
  rcases r2 with ⟨l2, r2⟩
  simp only [beqR, Bool.and_eq_true] at h
  rw [Semantics.EquationTerm.eq_of_beq h.1, Semantics.EquationTerm.eq_of_beq h.2]

theorem shares_check : sig.rules.all (fun r => keepS r || beqR r rComb || beqR r rCombD || beqR r rTrans ||
    beqR r rTransD) = true := by decide

theorem shares_cases {r : Semantics.RRule} (hr : r ∈ sig.rules) (hk : keepS r = false) :
    r = rComb ∨ r = rCombD ∨ r = rTrans ∨ r = rTransD := by
  have h := List.all_eq_true.1 shares_check r hr
  simp only [hk, Bool.false_or, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact .inl (eq_of_beqR h)
  · exact .inr (.inl (eq_of_beqR h))
  · exact .inr (.inr (.inl (eq_of_beqR h)))
  · exact .inr (.inr (.inr (eq_of_beqR h)))

/-- **The combinations of publishable shares are publishable.** Two shares of `enc(m, pk(plus(x, y)))` give
    `m`: both keys are publishable, so the key is; or the authenticator's key `x` is publishable and the
    sibling's share was read (`ReadSecret`), which corrupts the nonce. -/
theorem shares_ok : ∀ tr : ProofTrace, tr.Invariant → ∀ r ∈ sig.rules, keepS r = false →
    ∀ (f : String) (args : List Bytes) (b : Bytes), r.rewrite? f args = some b →
      (∀ a ∈ args, a.Publishable tr) → b.Publishable tr := by
  intro tr _ r hr hk f args b hrw h
  rcases shares_cases hr hk with rfl | rfl | rfl | rfl
  · -- comb(pdec(enc(m, pk(plus(k1, k2))), k1), pdec(…, k2)) = m
    obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
    simp only [rComb, instEquationTerms, instEquationTerm] at h ⊢
    generalize (s.lookup 0).getD (node "⊥" []) = m at h ⊢
    generalize (s.lookup 1).getD (node "⊥" []) = k1 at h ⊢
    generalize (s.lookup 2).getD (node "⊥" []) = k2 at h ⊢
    obtain ⟨hc, hk1, hs1⟩ := pdec_inv (h (node "pdec" [node "enc" [m, node "pk" [node "plus" [k1, k2]]], k1]) (by simp))
    obtain ⟨-, hk2, hs2⟩ := pdec_inv (h (node "pdec" [node "enc" [m, node "pk" [node "plus" [k1, k2]]], k2]) (by simp))
    obtain ⟨hm, henc⟩ := enc_inv hc
    rcases henc with ⟨hflow, hp⟩ | hpub
    · obtain ⟨S, A, As, x, y, hkey, hxw, hyw, hlx, hly, hlm⟩ := (hp : NonceOK _ m tr)
      simp only [hplus, node_eq_node, List.cons.injEq, and_true, true_and] at hkey
      obtain ⟨rfl, rfl⟩ := hkey
      -- `k1 = x` is no sibling's key
      have hk1p : k1.Publishable tr := by
        rcases hs1 with ⟨B, S', -, hl', -, -⟩ | hp1
        · exact (xL_ne_yL (hlx.symm.trans hl')).elim
        · exact hp1
      rcases hs2 with ⟨B, S', -, hl', hsib, hread⟩ | hp2
      · -- the sibling's share was read
        obtain ⟨rfl, rfl⟩ := yL_inj (hly.symm.trans hl')
        refine ⟨hm, ?_⟩
        rw [hlm]
        intro trL hL _
        have hx := corrupt_of_canFlow hk1p.2
        rw [hlx] at hx
        exact ⟨⟨.inr (Logged.later hL hx), .inl (Logged.later hL (by simpa [henc, hpk] using hsib))⟩,
          .inr (.inr ⟨_, Logged.later hL hread⟩)⟩
      · -- both keys are publishable
        refine ⟨hm, fun trL hL hc' => hflow trL hL ?_⟩
        rw [plus_label]
        simp only [Label.isCorrupt_meet, Label.isCorrupt_pub, and_true]
        exact ⟨hk1p.2 trL hL hc', hp2.2 trL hL hc'⟩
    · exact hpub
  · -- comb(pdec(c, k1), pdec(c, k2)) = dec(c, plus(k1, k2))
    obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
    simp only [rCombD, instEquationTerms, instEquationTerm] at h ⊢
    generalize (s.lookup 0).getD (node "⊥" []) = c at h ⊢
    generalize (s.lookup 1).getD (node "⊥" []) = k1 at h ⊢
    generalize (s.lookup 2).getD (node "⊥" []) = k2 at h ⊢
    obtain ⟨hc, hk1, -⟩ := pdec_inv (h (node "pdec" [c, k1]) (by simp))
    obtain ⟨-, hk2, -⟩ := pdec_inv (h (node "pdec" [c, k2]) (by simp))
    exact dec_pub hc (plus_inv hk1 hk2)
  · -- transform(pdec(enc(m, pk(k)), k)) = m
    obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
    simp only [rTrans, instEquationTerms, instEquationTerm] at h ⊢
    generalize (s.lookup 0).getD (node "⊥" []) = m at h ⊢
    generalize (s.lookup 1).getD (node "⊥" []) = k at h ⊢
    obtain ⟨hc, hk, hs⟩ := pdec_inv (h (node "pdec" [node "enc" [m, node "pk" [k]], k]) (by simp))
    obtain ⟨hm, henc⟩ := enc_inv hc
    rcases henc with ⟨hflow, hp⟩ | hpub
    · obtain ⟨S, A, As, x, y, hkey, hxw, hyw, hlx, hly, hlm⟩ := (hp : NonceOK _ m tr)
      rcases hs with ⟨B, S', -, hl', -, -⟩ | hkp
      · -- the key `plus(x, y)` is no sibling's key
        rw [hkey, hplus, plus_label, hlx, hly] at hl'
        exact (meet_ne_yL hl').elim
      · exact ⟨hm, fun trL hL hc' => hflow trL hL (hkp.2 trL hL hc')⟩
    · exact hpub
  · -- transform(pdec(c, k)) = dec(c, k)
    obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
    simp only [rTransD, instEquationTerms, instEquationTerm] at h ⊢
    generalize (s.lookup 0).getD (node "⊥" []) = c at h ⊢
    generalize (s.lookup 1).getD (node "⊥" []) = k at h ⊢
    obtain ⟨hc, hk, -⟩ := pdec_inv (h (node "pdec" [c, k]) (by simp))
    exact dec_pub hc hk

instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows :=
  Tamarin.App.attackerPublishable_obl keepS sig_knownS (fun _ _ B hB => by rw [blindSyms_eq] at hB; cases hB) shares_ok

#combine +toplevel into Bytes.publishable_of_attackerKnows from DY.Literal, DY.Random, App

/-! ## The authenticator's combination -/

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

theorem rCombD_mem : rCombD ∈ sig.rules := by
  have h : beqR (sig.rules[4]'(by decide)) rCombD = true := by decide
  rw [← eq_of_beqR h]
  exact List.getElem_mem _

/-- **The authenticator's output** `comb(pdec(c, a), pdec(c, b))`: the message `m` if
    `c = enc(m, pk(plus(a, b)))` (the derived rule), and the stuck `dec(c, plus(a, b))` otherwise. -/
theorem comb_cases (c a b : Bytes) :
    (∃ m, c = node "enc" [m, node "pk" [node "plus" [a, b]]] ∧
      comb(node "pdec" [c, a], node "pdec" [c, b]) = m) ∨
    comb(node "pdec" [c, a], node "pdec" [c, b]) = node "dec" [c, node "plus" [a, b]] := by
  rcases app_cases "comb" [node "pdec" [c, a], node "pdec" [c, b]] with ⟨-, hnone⟩ | ⟨r, hr, hrw⟩
  · exfalso
    have := hnone rCombD rCombD_mem
    simp [Semantics.RRule.rewrite?, rCombD, matchEquationTerms, matchEquationTerm, node_view, List.lookup] at this
  · have hk : keepS r = false := by
      have := Semantics.RRule.root?_of_rewrite hrw
      simp [keepS, this]
    rcases shares_cases hr hk with rfl | rfl | rfl | rfl
    · obtain ⟨-, s, hargs, hb⟩ := rewrite_sound hrw
      simp only [instEquationTerms, instEquationTerm, List.cons.injEq, node_eq_node, true_and, and_true] at hargs
      obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := hargs
      exact .inl ⟨_, rfl, hb⟩
    · obtain ⟨-, s, hargs, hb⟩ := rewrite_sound hrw
      simp only [instEquationTerms, instEquationTerm, List.cons.injEq, node_eq_node, true_and, and_true] at hargs
      obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := hargs
      exact .inr hb
    · exact absurd (rewrite_sound hrw).1 (by decide)
    · exact absurd (rewrite_sound hrw).1 (by decide)

/-! ## The rules keep the invariant -/

/-- The invariant of premise `k` of a rule step. -/
theorem prem_at {ps : List (Prem Fact)} {tr : ProofTrace}
    (h : ∀ p ∈ ps, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) (k : Nat) (hk : k < ps.length) :
    PersistentGlobalState.GlobalStateInv.Invariant (ps[k]).fact tr := h _ (List.getElem_mem hk)

/-- Fresh values with the public label. -/
abbrev pubL {V : Type} : V → Nat → (Bytes → Label) × Usage := fun _ _ => (fun _ => Label.pub, Usage.nothing)

/-- A registration's keys: `~x` the authenticator's, `~y` the sibling's. -/
def regL (A As S : Bytes) : Nat → (Bytes → Label) × Usage
  | 0 => (fun _ => xL A S, Usage.nothing)
  | _ => (fun _ => yL As S, Usage.nothing)

/-- A registered public key `pk(plus(x, y))` is publishable. -/
theorem pk_pub {tr : ProofTrace} {p x y A As S : Bytes} (hp : p = pk(plus(x, y))) (hx : keyInv x (xL A S) tr)
    (hy : keyInv y (yL As S) tr) : p.Publishable tr := by
  rw [hp, hpk, hplus]; exact pk_publishable (plus_inv hx.1 hy.1)

theorem get_pk_ok : RuleInv Get_pk pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [Get_pk])
  simp only [Get_pk, List.getElem_cons_zero, Prem.fact, stateInv_user] at h0
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ⟨by simp [Get_pk], ?_⟩⟩
  obtain ⟨x, y, hp, hx, hy⟩ := h0
  intro o ho
  simp only [Get_pk, List.mem_singleton] at ho
  subst ho
  exact pk_pub hp (keyInv_later hle hx) (keyInv_later hle hy)⟩

theorem client_1_ok : RuleInv Client_1 pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [Client_1])
  simp only [Client_1, List.getElem_cons_zero, Prem.fact, stateInv_user] at h0
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ⟨by simp [Client_1], ?_⟩⟩
  obtain ⟨x, y, hp, hx, hy⟩ := h0
  intro o ho
  simp only [Client_1, List.mem_singleton] at ho
  subst ho
  exact pk_pub hp (keyInv_later hle hx) (keyInv_later hle hy)⟩

theorem register_ok : RuleInv Register (fun σ => regL σ.Auth σ.Sibling σ.Server) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Register]⟩⟩
  have hx := lift3 hle (hfr 0 (by decide))
  have hy := lift3 hle (hfr 1 (by decide))
  simp only [regL] at hx hy
  rule_concs Register
  · exact ⟨hx.1, hx.2.1⟩
  · exact ⟨hy.1, hy.2.1⟩
  · exact ⟨_, _, rfl, ⟨hx.1, hx.2.1⟩, ⟨hy.1, hy.2.1⟩⟩⟩

theorem reveal_a_ok : RuleInv Reveal_LtkA pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [Reveal_LtkA])
  simp only [Reveal_LtkA, List.getElem_cons_zero, Prem.fact, stateInv_user] at h0
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Reveal_LtkA], ?_⟩⟩
  obtain ⟨hi, hl⟩ := keyInv_later hle h0
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.LtkRevealA σ.Auth σ.Server) (by simp [Reveal_LtkA])
  intro o ho
  simp only [Reveal_LtkA, List.mem_singleton] at ho
  subst ho
  exact ⟨hi, by rw [hl]; exact fun trL hL _ => ⟨j, actionAt_later hL hj⟩⟩⟩

theorem reveal_as_ok : RuleInv Reveal_LtkAs pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [Reveal_LtkAs])
  simp only [Reveal_LtkAs, List.getElem_cons_zero, Prem.fact, stateInv_user] at h0
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Reveal_LtkAs], ?_⟩⟩
  obtain ⟨hi, hl⟩ := keyInv_later hle h0
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.LtkRevealAs σ.Sibling σ.Server) (by simp [Reveal_LtkAs])
  intro o ho
  simp only [Reveal_LtkAs, List.mem_singleton] at ho
  subst ho
  exact ⟨hi, by rw [hl]; exact fun trL hL _ => ⟨j, actionAt_later hL hj⟩⟩⟩

theorem compromise_ok : RuleInv Compromise_Secret_Channel pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [Compromise_Secret_Channel])
  simp only [Compromise_Secret_Channel, List.getElem_cons_zero, Prem.fact, stateInv_user] at h0
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Compromise_Secret_Channel], ?_⟩⟩
  obtain ⟨c, y, S, hsh, hc, hy, hsib⟩ := h0
  rw [hpdec, hpdec, node_eq_node] at hsh
  simp only [List.cons.injEq, and_true, true_and] at hsh
  obtain ⟨hc', rfl⟩ := hsh
  have hle' := Trace.erase.mono _ _ hle
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.ReadSecret σ.Sibling pdec(enc(σ.n, σ.pk), σ.y))
    (by simp [Compromise_Secret_Channel])
  have hc2 := Bytes.Publishable.mono_fast _ _ _ hle hc
  have hy2 := keyInv_later hle hy
  intro o ho
  simp only [Compromise_Secret_Channel, List.mem_singleton] at ho
  subst ho
  rw [hpdec, hc']
  refine pdec_pub hc2.1 hy2.1 (.inl ⟨σ.Sibling, S, Bytes.wellFormed_of_invariant _ _ hy2.1, hy2.2,
    hsib.later hle', ⟨j, ?_⟩⟩)
  rw [← hc']
  exact hj⟩

theorem server_1_ok : RuleInv Server_1 (fun σ _ => (fun v => nL σ.Server σ.Auth σ.Sibling enc(v, σ.pk), Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 := prem_at hprems 1 (by simp [Server_1])
  simp only [Server_1, List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact, stateInv_user] at h1
  obtain ⟨x, y, hp, hx, hy⟩ := h1
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have hn : (Server_1.n fr).Invariant tr' ∧ (Server_1.n fr).label tr' = nL σ.Server σ.Auth σ.Sibling
      enc(Server_1.n fr, σ.pk) := let h := lift3 hle (hfr 0 (by decide)); ⟨h.1, h.2.1⟩
  have hx' := keyInv_later hle hx
  have hy' := keyInv_later hle hy
  refine ⟨?_, ?_⟩
  · rule_concs Server_1
    exact ⟨σ.Server, σ.Auth, σ.Sibling, x, y, hp, hx', hy', hn.1, hn.2⟩
  · intro o ho
    simp only [Server_1, List.mem_singleton] at ho
    subst ho
    have hl := hn.2
    simp only [hp, henc, hpk, hplus] at hl ⊢
    refine enc_pub hn.1 (plus_inv hx'.1 hy'.1) (.inl ⟨?_, ?_⟩)
    · rw [plus_label, hx'.2, hy'.2, hl]
      intro trL _ hc
      simp only [Label.isCorrupt_meet, Label.isCorrupt_pub, and_true] at hc
      obtain ⟨hcx, hcy⟩ := hc
      exact ⟨⟨.inr hcx, .inr hcy⟩, .inr (.inl ⟨hcx, hcy⟩)⟩
    · exact ⟨σ.Server, σ.Auth, σ.Sibling, x, y, by rw [hplus], Bytes.wellFormed_of_invariant _ _ hx'.1,
        Bytes.wellFormed_of_invariant _ _ hy'.1, hx'.2, hy'.2, by simp only [hl, henc, hpk]⟩⟩

theorem authenticator_1_ok : RuleInv Authenticator_1 pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [Authenticator_1])
  simp only [Authenticator_1, List.getElem_cons_zero, Prem.fact, stateInv_In] at h0
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h' := Bytes.Publishable.mono_fast _ _ _ hle h0
  refine ⟨?_, ?_⟩
  · rule_concs Authenticator_1
    exact h'
  · intro o ho
    simp only [Authenticator_1, List.mem_singleton] at ho
    subst ho
    exact h'⟩

theorem sibling_1_ok : RuleInv Sibling_1 pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [Sibling_1])
  have h1 := prem_at hprems 1 (by simp [Sibling_1])
  simp only [Sibling_1, List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact, stateInv_In, stateInv_user] at h0 h1
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ hlog => ⟨?_, by simp [Sibling_1]⟩⟩
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.Sibling σ.Sibling enc(σ.n, σ.pk)) (by simp [Sibling_1])
  rule_concs Sibling_1
  exact ⟨_, _, σ.Server, rfl, Bytes.Publishable.mono_fast _ _ _ hle h0, keyInv_later hle h1, ⟨j, hj⟩⟩⟩

theorem authenticator_2_ok : RuleInv Authenticator_2 pubL := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := prem_at hprems 0 (by simp [Authenticator_2])
  have h1 := prem_at hprems 1 (by simp [Authenticator_2])
  have h2 := prem_at hprems 2 (by simp [Authenticator_2])
  simp only [Authenticator_2, List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact, stateInv_user] at h0 h1 h2
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Authenticator_2], ?_⟩⟩
  have hle' := Trace.erase.mono _ _ hle
  obtain ⟨jA, hjA⟩ := actionAt_of_logged hlog (a := Action.Authenticator σ.Auth enc(σ.n, σ.pk))
    (by simp [Authenticator_2])
  obtain ⟨c, y, S2, hsh, -, hy, hsib⟩ := h0
  rw [hpdec, hpdec, node_eq_node] at hsh
  simp only [List.cons.injEq, and_true, true_and] at hsh
  obtain ⟨hc', rfl⟩ := hsh
  have hy' := keyInv_later hle hy
  have hx' := keyInv_later hle h2
  have hcp := Bytes.Publishable.mono_fast _ _ _ hle h1
  intro o ho
  simp only [Authenticator_2, List.mem_singleton] at ho
  subst ho
  rw [hpdec, hpdec]
  rcases comb_cases enc(σ.n, σ.pk) σ.x σ.y with ⟨m, hc, heq⟩ | heq
  · rw [heq]
    rw [hc] at hcp
    obtain ⟨hm, henc'⟩ := enc_inv hcp.1
    rcases henc' with ⟨-, hp⟩ | hmp
    · obtain ⟨S0, A0, As0, x0, y0, hkey, -, -, hlx, hly, hlm⟩ := (hp : NonceOK _ m tr')
      simp only [hplus, node_eq_node, List.cons.injEq, and_true, true_and] at hkey
      obtain ⟨rfl, rfl⟩ := hkey
      obtain ⟨rfl, rfl⟩ := xL_inj (hx'.2.symm.trans hlx)
      obtain ⟨rfl, -⟩ := yL_inj (hy'.2.symm.trans hly)
      refine ⟨hm, ?_⟩
      rw [hlm]
      intro trL hL _
      have hcc : enc(m, pk(node "plus" [σ.x, σ.y])) = enc(σ.n, σ.pk) := by rw [hc, henc, hpk]
      rw [hcc]
      have hsib' : Logged trL (.Sibling σ.Sibling enc(σ.n, σ.pk)) := by rw [← hc'] at hsib; exact (hsib.later hle').later hL
      have haut : Logged trL (.Authenticator σ.Auth enc(σ.n, σ.pk)) := ⟨jA, actionAt_later hL hjA⟩
      exact ⟨⟨.inl haut, .inl hsib'⟩, .inl ⟨haut, hsib'⟩⟩
    · exact hmp
  · rw [heq]
    exact dec_pub hcp.1 (plus_inv hx'.1 hy'.1)⟩

theorem server_2_ok : RuleInv Server_2 pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' _ _ _ => ⟨by simp [Server_2], ?_⟩⟩
  intro o ho
  simp only [Server_2, List.mem_singleton] at ho
  subst ho
  exact pub_publishable _ _⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, get_pk_ok⟩
  · exact ⟨_, register_ok⟩
  · exact ⟨_, reveal_a_ok⟩
  · exact ⟨_, reveal_as_ok⟩
  · exact ⟨_, compromise_ok⟩
  · exact ⟨_, client_1_ok⟩
  · exact ⟨_, server_1_ok⟩
  · exact ⟨_, authenticator_1_ok⟩
  · exact ⟨_, sibling_1_ok⟩
  · exact ⟨_, authenticator_2_ok⟩
  · exact ⟨_, server_2_ok⟩

/-! ## The lemmas -/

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

/-- The invariant of a stored fact, on the trace. -/
theorem stored_es {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) {k : Nat} {f : Fact} (hk : es[k]? = some (.st (.user f))) : FactInv.inv f trP := by
  have h := stored_inv hinv (i := k) (f := LFact.user f) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact FactInv.inv_later f _ _ (Trace.prefix_le trP k) h

/-- **The server's nonce was known before `Auth`**: what corrupts it was logged before. -/
theorem auth_core {tr : ExecTrace} (hr : tr.Reachable transition) {S A As t : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.Auth S A As t))) :
    ∃ h, h < i ∧ NonceC S A As t (tr.prefix h) := by
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨es, hes, hreach⟩ := build_of_reachable trace_disjoint hr
  have hi' := hi
  rw [hes] at hi'
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi'
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hreach hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Get_pk, Register, Reveal_LtkA, Reveal_LtkAs, Compromise_Secret_Channel, Client_1, Server_1,
    Authenticator_1, Sibling_1, Authenticator_2] at hact; done)
  simp only [Server_2, List.mem_singleton, Action.Auth.injEq] at hact
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hact
  have hln : hs.length = 3 := by have := hstep.checks.1; simpa [Server_2] using this
  match hs, hln with
  | [h0, h1, h2], _ =>
    obtain ⟨hlt0, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Server_2]))
    obtain ⟨-, hf1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [Server_2]))
    obtain ⟨-, hf2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [Server_2]))
    simp only [Server_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hf0 hf1 hf2 hlt0
    have hn := stored_inv hinv (i := h0) (f := LFact.In σ.n) (by rw [hes, at?_build_st trace_disjoint es h0, hf0]; rfl)
    simp only [stateInv_In] at hn
    have hs1 : FactInv.inv (Fact.Server_1 σ.pk σ.n) trP := stored_es hinv hes hf1
    have hpk' : FactInv.inv (Fact.Pk σ.Server σ.Auth σ.Sibling σ.pk) trP := stored_es hinv hes hf2
    obtain ⟨S1, A1, As1, x, y, hp1, hx1, hy1, -, hnl⟩ := hs1
    obtain ⟨x', y', hp2, hx2, hy2⟩ := hpk'
    rw [hp1, hpk, hpk, hplus, hplus, node_eq_node] at hp2
    simp only [List.cons.injEq, node_eq_node, and_true, true_and] at hp2
    obtain ⟨rfl, rfl⟩ := hp2
    obtain ⟨rfl, rfl⟩ := xL_inj (hx1.2.symm.trans hx2.2)
    obtain ⟨rfl, -⟩ := yL_inj (hy1.2.symm.trans hy2.2)
    refine ⟨h0, hlt0, ?_⟩
    have hc := corrupt_of_canFlow hn.2
    rw [Bytes.label.mono σ.n _ _ (Trace.prefix_le trP h0) (Bytes.wellFormed_of_invariant _ _ hn.1), hnl,
      Trace.erase_prefix] at hc
    exact hc

/-- An action logged on the prefix before `h`, with `h < i`, is logged before `i`. -/
theorem before {tr : ExecTrace} {h i : Nat} (hlt : h < i) {a : Action} (ha : Logged (tr.prefix h) a) :
    ∃ j, ActionAt tr j (LAction.user a) ∧ j < i := by
  obtain ⟨j, hj⟩ := ha
  obtain ⟨hjh, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hj', by omega⟩

theorem Client_Auth_Both_Responds_Or_Either_Revealed_proof : Client_Auth_Both_Responds_Or_Either_Revealed := by
  intro tr hr _ _ S A As t i hi
  obtain ⟨h, hlt, ⟨h1, h2⟩, -⟩ := auth_core hr hi
  exact ⟨h1.imp (before hlt) (before hlt), h2.imp (before hlt) (before hlt)⟩

theorem Client_Auth_Both_Responds_Or_Both_Revealed_Or_Communication_Compromised_proof :
    Client_Auth_Both_Responds_Or_Both_Revealed_Or_Communication_Compromised := by
  intro tr hr _ _ S A As t i hi
  obtain ⟨h, hlt, -, h3⟩ := auth_core hr hi
  rcases h3 with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨s, j, hj⟩
  · exact .inl (.inl ⟨before hlt ha, before hlt hs⟩)
  · exact .inl (.inr ⟨before hlt ha, before hlt hs⟩)
  · exact .inr ⟨s, j, (actionAt_prefix hj).2⟩

end CTA

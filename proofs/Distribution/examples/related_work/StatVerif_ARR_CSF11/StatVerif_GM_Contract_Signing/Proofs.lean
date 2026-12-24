/-
  Design document §14 item 37 (D201, D202): the lemma `aborted_and_resolved_exclusive` of
  `examples/related_work/StatVerif_ARR_CSF11/StatVerif_GM_Contract_Signing.spthy` (the contract
  signing protocol of Garay, Jakobsson and MacKenzie, as modelled for StatVerif, with private contract
  signatures `pcs`), proven with Bob DyLean's methodology, without hypotheses.

  Labels (`TamarinDyLean/ProtocolProofs/BlindSig.lean`): the signature `sign(sk, m)` has the role `recSigR` (a
  signature that reveals its message, key first: `check_getmsg(pk(sk), sign(sk, m)) = m`); `pcs` is
  a generic symbol, so `convertpcs(zsk, pcs(sign(xsk, xc), ypk, pk(zsk))) = sign(xsk, xc)` returns a
  publishable argument of a publishable node; `convertpcs` itself has the role `mac` with a true
  predicate, so the TTP's `convertpcs(skT, pcsig)` is publishable even when the check of its
  argument failed (the TTP's `Eq` restrictions are not part of the invariant). The TTP's seed is
  secret; the signature predicate of its usage says that the signed message is the `pcsig1` of an
  `Abort1` step, or the pair of a `Resolve2` or `Resolve1` step, with that step's `Answered(ct)` and
  `Eq(checkpcs(…), true)`.

  An abort certificate `sign(skT, pcs(sign(sk1, ct), pk(ysk), pk(skT)))` is therefore the output of an
  `Abort1` step whose check `checkpcs(ct', …, pcs(sign(sk1, ct), …)) = true` (restriction
  `Eq_checks_succeed`) forces `ct' = ct`; a resolve certificate `sign(skT, <sign(sk1, ct),
  sign(sk2, ct)>)` is the output of a `Resolve2` or `Resolve1` step whose converted signature is
  `sign(xsk, ct')` for its `ct'`, so again `ct' = ct`. Both steps logged `Answered(ct)`, so they are
  one step (restriction `Answered_unique`), which cannot log both `Abort1(ct)` and `Resolve…(ct)`.
-/
import Distribution.examples.related_work.StatVerif_ARR_CSF11.StatVerif_GM_Contract_Signing.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.BlindSig
import TamarinDyLean.ProtocolProofs.Multiset

open DY Tamarin
open Tamarin.Notation

namespace StatVerif_GM_Contract_Signing

namespace Excl

#tamarin_proof_traces roles [("sign_u", .recSigR), ("convertpcs", .mac)]

#tamarin_disjointness

/-! ## Labels, usages and predicates -/

def ttpU : Usage := { type := "StatVerifGMTTP", tag := "", data := none }

/-- The TTP signed `m` with its seed `k` at step `i`: the `pcsig1` of an `Abort1` step, or the pair of a
    `Resolve2` or `Resolve1` step, with the step's `Answered(ct)` and its `checkpcs` check. -/
def TTPOK (k m : Bytes) (E : ExecTrace) : Prop :=
  ∃ i ct, ActionAt E i (LAction.user (Action.Answered ct)) ∧
    ((∃ a b, ActionAt E i (LAction.user (Action.Eq checkpcs(ct, a, b, pk(k), m) true())) ∧
        ActionAt E i (LAction.user (Action.Abort1 ct))) ∨
     (∃ a b pcsig s2, m = ⟪convertpcs(k, pcsig), s2⟫ ∧
        ActionAt E i (LAction.user (Action.Eq checkpcs(ct, a, b, pk(k), pcsig) true())) ∧
        ActionAt E i (LAction.user (Action.Resolve2 ct))) ∨
     (∃ a b pcsig s1, m = ⟪s1, convertpcs(k, pcsig)⟫ ∧
        ActionAt E i (LAction.user (Action.Eq checkpcs(ct, a, b, pk(k), pcsig) true())) ∧
        ActionAt E i (LAction.user (Action.Resolve1 ct))))

theorem ttpOK_later {k m : Bytes} {E1 E2 : ExecTrace} (hle : E1 ≤ E2) (h : TTPOK k m E1) : TTPOK k m E2 := by
  obtain ⟨i, ct, ha, h⟩ := h
  refine ⟨i, ct, actionAt_later hle ha, ?_⟩
  rcases h with ⟨a, b, h1, h2⟩ | ⟨a, b, p, s, hm, h1, h2⟩ | ⟨a, b, p, s, hm, h1, h2⟩
  · exact .inl ⟨a, b, actionAt_later hle h1, actionAt_later hle h2⟩
  · exact .inr (.inl ⟨a, b, p, s, hm, actionAt_later hle h1, actionAt_later hle h2⟩)
  · exact .inr (.inr ⟨a, b, p, s, hm, actionAt_later hle h1, actionAt_later hle h2⟩)

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  signPredK k u m tr := u = ttpU ∧ TTPOK k m tr.erase
  commit _ := False
  hashPred _ _ := False
  macPred _ _ _ := True

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  signPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    exact ⟨h.1, ttpOK_later (Trace.erase.mono _ _ hle) h.2⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The TTP's seed: secret, of usage `ttpU`. -/
def keyOf (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage ttpU tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .TTP k => keyOf k tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | TTP k => exact lift3 hle h

/-- The certificates: the TTP signed them. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .AbortCert ct => ∃ k sk1 ysk,
        TTPOK k (node "pcs" [node "sign_u" [sk1, ct], node "pk" [ysk], node "pk" [k]]) tr.erase
    | .ResolveCert ct => ∃ k sk1 sk2,
        TTPOK k (node "pair" [node "sign_u" [sk1, ct], node "sign_u" [sk2, ct]]) tr.erase
    | _ => True

/-! ## The trace invariant, and the attacker-knowledge theorem -/

#combine +toplevel into Trace.Invariant, Trace.publishable_of_baseAttackerKnows from
  DY.Network, DY.Random,
  DY.PersistentGlobalState.State (Tamarin.LFact Fact),
  DY.ProtocolEvent (Tamarin.RuleInstance Action)

/-- Without the signature check and the conversion, the theory's equations are known to the label
    theory (the check `checkpcs(…) = true` is a user test). -/
theorem sig_known : KnownEqs (sig.keep keepB) :=
  KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

instance : DHDrop := ⟨fun tr _ => dhDropAt_default (fun _ => rfl) tr⟩

instance : BPDrop := ⟨fun _ _ => Or.inl rfl⟩

theorem blindSyms_eq : sig.blindSyms = [] := by decide

instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows :=
  Tamarin.App.attackerPublishable_extra sig_known (fun _ _ B hB => by rw [blindSyms_eq] at hB; cases hB)

#combine +toplevel into Bytes.publishable_of_attackerKnows from DY.Literal, DY.Random, App

/-! ## Terms -/

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hsign (k m : Bytes) : sign_u(k, m) = node "sign_u" [k, m] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpcs (a b c : Bytes) : pcs(a, b, c) = node "pcs" [a, b, c] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem htrue : true() = node "true" [] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem sign_role : AppRoles.role "sign_u" = some .recSigR := by decide
theorem conv_role : AppRoles.role "convertpcs" = some .mac := by decide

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
  | none => exact .inl ⟨rfl, List.findSome?_eq_none_iff.1 hfs⟩
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact .inr ⟨r, hr, hrw⟩

/-- The equation with `checkpcs` at its root. -/
def checkL : Semantics.EquationTerm := .app "checkpcs" [.var 0, .app "pk" [.var 1], .var 2, .var 3,
  .app "pcs" [.app "sign_u" [.var 1, .var 0], .var 2, .var 3]]
/-- The equation with `convertpcs` at its root. -/
def convL : Semantics.EquationTerm := .app "convertpcs" [.var 0, .app "pcs" [.app "sign_u" [.var 1, .var 2], .var 3, .app "pk" [.var 0]]]
def convR : Semantics.EquationTerm := .app "sign_u" [.var 1, .var 2]

/-- An equation with root `g` is the one given. -/
def rootIs (g : String) (L : Semantics.EquationTerm) (rr : Semantics.RRule) : Bool :=
  match rr.lhs with
  | .app h _ => h != g || Semantics.EquationTerm.beq rr.lhs L
  | .var _ => true

theorem check_root : sig.rules.all (rootIs "checkpcs" checkL) = true := by decide
theorem conv_root : sig.rules.all (rootIs "convertpcs" convL) = true := by decide
theorem conv_mem : (sig.rules.any fun rr => Semantics.EquationTerm.beq rr.lhs convL && Semantics.EquationTerm.beq rr.rhs convR) = true := by decide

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

/-- **A successful check**: `checkpcs(xc, a, b, c, p) = true` only if `p = pcs(sign(xsk, xc), b, c)`. -/
theorem checkpcs_true {a1 a2 a3 a4 a5 : Bytes} (h : checkpcs(a1, a2, a3, a4, a5) = true()) :
    ∃ xsk, a5 = node "pcs" [node "sign_u" [xsk, a1], a3, a4] := by
  rw [htrue] at h
  rcases app_cases "checkpcs" [a1, a2, a3, a4, a5] with ⟨he, -⟩ | ⟨rr, hr, hrw⟩
  · rw [he] at h; exact absurd (node_inj h).1 (by decide)
  · have hl := lhs_of_root check_root hr hrw
    rcases rr with ⟨lhs, rhs⟩
    simp only at hl
    subst hl
    obtain ⟨-, s, hargs, -⟩ := rewrite_sound hrw
    simp only [instEquationTerms, instEquationTerm, List.cons.injEq] at hargs
    obtain ⟨rfl, -, rfl, rfl, rfl, -⟩ := hargs
    exact ⟨_, rfl⟩

/-- An equation with root `g` is the one given, right-hand side included. -/
def rootIs2 (g : String) (L R : Semantics.EquationTerm) (rr : Semantics.RRule) : Bool :=
  match rr.lhs with
  | .app h _ => h != g || (Semantics.EquationTerm.beq rr.lhs L && Semantics.EquationTerm.beq rr.rhs R)
  | .var _ => true

theorem conv_root2 : sig.rules.all (rootIs2 "convertpcs" convL convR) = true := by decide

/-- **The conversion** of a private contract signature for the TTP's key `k`. -/
theorem conv_eval (k a b c : Bytes) :
    convertpcs(k, node "pcs" [node "sign_u" [a, b], c, node "pk" [k]]) = node "sign_u" [a, b] := by
  rcases app_cases "convertpcs" [k, node "pcs" [node "sign_u" [a, b], c, node "pk" [k]]] with ⟨-, hnone⟩ | ⟨rr, hr, hrw⟩
  · exfalso
    obtain ⟨rr, hr, hb⟩ := List.any_eq_true.1 conv_mem
    simp only [Bool.and_eq_true] at hb
    have h := hnone rr hr
    rcases rr with ⟨lhs, rhs⟩
    simp only at hb
    rw [Semantics.EquationTerm.eq_of_beq hb.1, Semantics.EquationTerm.eq_of_beq hb.2] at h
    simp [Semantics.RRule.rewrite?, convL, convR, matchEquationTerms, matchEquationTerm, node_view, List.lookup] at h
  · have h := List.all_eq_true.1 conv_root2 rr hr
    rcases rr with ⟨lhs, rhs⟩
    cases lhs using Semantics.EquationTerm.cases with
    | var n => simp [Semantics.RRule.rewrite?] at hrw
    | app g ps =>
      have hg := (rewrite_sound hrw).1
      subst hg
      simp only [rootIs2, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h
      have hL := Semantics.EquationTerm.eq_of_beq h.1
      have hR : rhs = convR := Semantics.EquationTerm.eq_of_beq h.2
      subst hR
      simp only [convL, Semantics.Term.app.injEq, true_and] at hL
      subst hL
      obtain ⟨-, s, hargs, hres⟩ := rewrite_sound hrw
      simp only [convR, instEquationTerms, instEquationTerm, List.cons.injEq] at hargs hres
      obtain ⟨-, h1, -⟩ := hargs
      obtain ⟨-, hl1⟩ := node_inj h1
      simp only [List.cons.injEq] at hl1
      obtain ⟨-, hl2⟩ := node_inj hl1.1
      simp only [List.cons.injEq, and_true] at hl2
      rw [hres, ← hl2.1, ← hl2.2]

theorem pub_generic : symGeneric "pcs" = true := by decide

theorem pair_pub {a b : Bytes} {tr : ProofTrace} (h : (node "pair" [a, b]).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨node_args_publishable (by decide) (by unfold shape; simp [reserved]) (by decide) h a (by simp),
    node_args_publishable (by decide) (by unfold shape; simp [reserved]) (by decide) h b (by simp)⟩

theorem pair_mk {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (node "pair" [a, b]).Publishable tr := by
  refine node_publishable ?_ (.inl (by decide))
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

theorem key_usage {k : Bytes} {tr : ProofTrace} (hk : keyOf k tr) : k.usage tr = ttpU := by
  rcases hk.2.2 with h | h
  · exact h
  · have hc := corrupt_of_canFlow h
    rw [hk.2.1] at hc
    exact hc.elim

theorem secret_not_pub {b : Bytes} {tr : ProofTrace} (hl : b.label tr = Label.secret) (hp : b.Publishable tr) :
    False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hl] at hc
  exact hc

theorem label_sign (k m : Bytes) (tr : ProofTrace) : (node "sign_u" [k, m]).label tr = m.label tr := by
  rw [node_label]
  have hd : ¬ ("sign_u" ∈ destructors ∨ "sign_u" = "pk") := by decide
  unfold labelRule
  simp only [hd, ↓reduceIte, shape_role sign_role (by decide)]
  rfl

/-- The TTP's signature of a publishable message that its predicate covers is publishable. -/
theorem sign_pub {k m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : keyOf k tr)
    (hp : TTPOK k m tr.erase) : (node "sign_u" [k, m]).Publishable tr := by
  refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, by rw [label_sign]; exact hm.2⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hk.1
    · exact hm.1
  · rw [shape_role sign_role (by decide)]
    simp only [roleShape, invExtra]
    left
    show AppPreds.signPredK k (k.usage tr) m tr
    rw [key_usage hk]
    exact ⟨rfl, hp⟩

/-- A publishable signature under the TTP's seed is covered by its predicate. -/
theorem sign_inv {k m : Bytes} {tr : ProofTrace} (hk : keyOf k tr) (h : (node "sign_u" [k, m]).Publishable tr) :
    TTPOK k m tr.erase := by
  have hi := h.1
  rw [node_Invariant, shape_role sign_role (by decide)] at hi
  simp only [roleShape, invExtra] at hi
  rcases hi.2 with hp | hp
  · exact hp.2
  · exact (secret_not_pub hk.2.1 hp).elim

/-- The TTP's conversion of a publishable value is publishable: the converted signature, or a stuck
    `convertpcs` node (role `mac`, public). -/
theorem conv_pub {k p : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hp : p.Publishable tr) :
    (convertpcs(k, p)).Publishable tr := by
  rcases app_cases "convertpcs" [k, p] with ⟨he, -⟩ | ⟨rr, hr, hrw⟩
  · rw [he]
    have hsh : shape "convertpcs" [k, p] = .mac k p := by rw [shape_role conv_role (by decide)]; rfl
    refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hk
      · exact hp.1
    · rw [hsh]; exact .inl trivial
    · rw [node_label]
      have : labelRule tr "convertpcs" [k, p] (·.label tr) = Label.pub := by
        unfold labelRule
        rw [hsh]
        simp [destructors]
      rw [this]
      exact Label.canFlow_refl _ _
  · have h := List.all_eq_true.1 conv_root2 rr hr
    rcases rr with ⟨lhs, rhs⟩
    cases lhs using Semantics.EquationTerm.cases with
    | var n => simp [Semantics.RRule.rewrite?] at hrw
    | app g ps =>
      have hg := (rewrite_sound hrw).1
      subst hg
      simp only [rootIs2, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h
      have hL := Semantics.EquationTerm.eq_of_beq h.1
      have hR : rhs = convR := Semantics.EquationTerm.eq_of_beq h.2
      subst hR
      simp only [convL, Semantics.Term.app.injEq, true_and] at hL
      subst hL
      obtain ⟨-, s, hargs, hres⟩ := rewrite_sound hrw
      simp only [convR, instEquationTerms, instEquationTerm, List.cons.injEq] at hargs hres
      obtain ⟨-, h1, -⟩ := hargs
      rw [h1] at hp
      rw [hres]
      exact generic_args_pub pub_generic hp _ (by simp)

/-! ## The rules keep the invariant -/

theorem setup_ok : RuleInvF Setup_TTP (fun _ _ => (fun _ => Label.secret, ttpU)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, Setup_TTP, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Setup_TTP, List.mem_singleton] at hc
    subst hc
    exact h0
  · intro o ho
    simp only [Setup_TTP, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable h0.1⟩

theorem abort_ok : RuleInv Abort1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.TTP σ.skT))) (by simp [Abort1])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOf σ.skT tr := hk
  have hin := hprems (Prem.linear (LFact.In ⟪pub "abort", Abort1.msg σ fr⟫)) (by simp [Abort1])
  simp only [Prem.fact, stateInv_In, Abort1.msg, hpair] at hin
  have hp := (pair_pub (pair_pub (pair_pub (pair_pub hin).2).2).2).2
  refine ⟨by simp [eventInv_mkInstance, Abort1, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Abort1], ?_⟩⟩
  intro o ho
  simp only [Abort1, List.mem_singleton] at ho
  subst ho
  obtain ⟨i, hi⟩ := hlog
  rw [show Abort1.abortSig σ fr = node "sign_u" [σ.skT, σ.pcsig1] from hsign _ _]
  exact sign_pub (Bytes.Publishable.mono_fast _ _ _ hle hp) (lift3 hle hk)
    ⟨i, σ.ct, actionAt_of_loggedAt hi (by simp [Abort1]),
      .inl ⟨σ.pk1, σ.pk2, actionAt_of_loggedAt hi (by simp [Abort1]), actionAt_of_loggedAt hi (by simp [Abort1])⟩⟩⟩

theorem resolve2_ok : RuleInv Resolve2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.TTP σ.skT))) (by simp [Resolve2])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOf σ.skT tr := hk
  have hin := hprems (Prem.linear (LFact.In ⟪pub "resolve2", Resolve2.msg σ fr⟫)) (by simp [Resolve2])
  simp only [Prem.fact, stateInv_In, Resolve2.msg, hpair] at hin
  have h4 := (pair_pub (pair_pub (pair_pub (pair_pub hin).2).2).2).2
  have hpc := (pair_pub h4).1
  have hs2 := (pair_pub h4).2
  refine ⟨by simp [eventInv_mkInstance, Resolve2, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Resolve2], ?_⟩⟩
  intro o ho
  simp only [Resolve2, List.mem_singleton] at ho
  subst ho
  obtain ⟨i, hi⟩ := hlog
  have hk' := lift3 hle hk
  have hm : (⟪Resolve2.sig1 σ fr, σ.sig2⟫ : Bytes).Publishable tr' := by
    rw [hpair]
    exact pair_mk (conv_pub hk'.1 (Bytes.Publishable.mono_fast _ _ _ hle hpc)) (Bytes.Publishable.mono_fast _ _ _ hle hs2)
  rw [show Resolve2.resolveSig σ fr = node "sign_u" [σ.skT, ⟪Resolve2.sig1 σ fr, σ.sig2⟫] from hsign _ _]
  exact sign_pub hm hk'
    ⟨i, σ.ct, actionAt_of_loggedAt hi (by simp [Resolve2]),
      .inr (.inl ⟨σ.pk1, σ.pk2, σ.pcsig1, σ.sig2, rfl, actionAt_of_loggedAt hi (by simp [Resolve2]),
        actionAt_of_loggedAt hi (by simp [Resolve2])⟩)⟩⟩

theorem resolve1_ok : RuleInv Resolve1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.TTP σ.skT))) (by simp [Resolve1])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOf σ.skT tr := hk
  have hin := hprems (Prem.linear (LFact.In ⟪pub "resolve1", Resolve1.msg σ fr⟫)) (by simp [Resolve1])
  simp only [Prem.fact, stateInv_In, Resolve1.msg, hpair] at hin
  have h4 := (pair_pub (pair_pub (pair_pub (pair_pub hin).2).2).2).2
  have hs1 := (pair_pub h4).1
  have hpc := (pair_pub h4).2
  refine ⟨by simp [eventInv_mkInstance, Resolve1, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Resolve1], ?_⟩⟩
  intro o ho
  simp only [Resolve1, List.mem_singleton] at ho
  subst ho
  obtain ⟨i, hi⟩ := hlog
  have hk' := lift3 hle hk
  have hm : (⟪σ.sig1, Resolve1.sig2 σ fr⟫ : Bytes).Publishable tr' := by
    rw [hpair]
    exact pair_mk (Bytes.Publishable.mono_fast _ _ _ hle hs1) (conv_pub hk'.1 (Bytes.Publishable.mono_fast _ _ _ hle hpc))
  rw [show Resolve1.resolveSig σ fr = node "sign_u" [σ.skT, ⟪σ.sig1, Resolve1.sig2 σ fr⟫] from hsign _ _]
  exact sign_pub hm hk'
    ⟨i, σ.ct, actionAt_of_loggedAt hi (by simp [Resolve1]),
      .inr (.inr ⟨σ.pk2, σ.pk1, σ.pcsig2, σ.sig1, rfl, actionAt_of_loggedAt hi (by simp [Resolve1]),
        actionAt_of_loggedAt hi (by simp [Resolve1])⟩)⟩⟩

theorem witA_ok : RuleInv Witness_Aborted (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.TTP σ.skT))) (by simp [Witness_Aborted])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOf σ.skT tr := hk
  have hin := hprems (Prem.linear (LFact.In (Witness_Aborted.abortC σ fr))) (by simp [Witness_Aborted])
  simp only [Prem.fact, stateInv_In, Witness_Aborted.abortC, hsign, hpcs, hpk] at hin
  have hok := sign_inv hk hin
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [Witness_Aborted], by simp [Witness_Aborted]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Witness_Aborted, List.mem_singleton] at ha
  subst ha
  exact ⟨σ.skT, σ.sk1, σ.ysk, hok⟩⟩

theorem witR_ok : RuleInv Witness_Resolved (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.TTP σ.skT))) (by simp [Witness_Resolved])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOf σ.skT tr := hk
  have hin := hprems (Prem.linear (LFact.In (Witness_Resolved.resolveC σ fr))) (by simp [Witness_Resolved])
  simp only [Prem.fact, stateInv_In, Witness_Resolved.resolveC, hsign, hpair] at hin
  have hok := sign_inv hk hin
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [Witness_Resolved], by simp [Witness_Resolved]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Witness_Resolved, List.mem_singleton] at ha
  subst ha
  exact ⟨σ.skT, σ.sk1, σ.sk2, hok⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, abort_ok.toF⟩
  · exact ⟨_, resolve2_ok.toF⟩
  · exact ⟨_, resolve1_ok.toF⟩
  · exact ⟨_, witA_ok.toF⟩
  · exact ⟨_, witR_ok.toF⟩

/-! ## The lemma -/

/-- One step does not log both `Abort1(ct)` and `Resolve2(ct)` or `Resolve1(ct)`. -/
theorem abort_resolve_disjoint {tr : ExecTrace} (h : tr.Reachable transition) {i : Nat} {ct : Bytes}
    (hA : ActionAt tr i (LAction.user (Action.Abort1 ct)))
    (hR : ActionAt tr i (LAction.user (Action.Resolve2 ct)) ∨ ActionAt tr i (LAction.user (Action.Resolve1 ct))) :
    False := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hA
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases hR with hR | hR <;>
  · obtain ⟨ri', hri', hmem'⟩ := (actionAt_build trace_disjoint es i _).1 hR
    rw [hri] at hri'
    simp only [Option.some.injEq, Entry.ev.injEq] at hri'
    subst hri'
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq] at hmem'
    obtain ⟨b, hb, rfl⟩ := hmem'
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Setup_TTP, Abort1, Resolve2, Resolve1, Witness_Aborted, Witness_Resolved] at hact hb

/-- **`aborted_and_resolved_exclusive`**: no contract has both an abort and a resolve certificate. -/
theorem aborted_and_resolved_exclusive_proof : aborted_and_resolved_exclusive := by
  intro tr h hlin hres ⟨ct, i, j, hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨k, sk1, ysk, hA⟩ : ∃ k sk1 ysk,
      TTPOK k (node "pcs" [node "sign_u" [sk1, ct], node "pk" [ysk], node "pk" [k]]) (trP.prefix i).erase :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨rj, hrj, hmemj⟩ := hj
  obtain ⟨k', sk1', sk2', hR⟩ : ∃ k sk1 sk2,
      TTPOK k (node "pair" [node "sign_u" [sk1, ct], node "sign_u" [sk2, ct]]) (trP.prefix j).erase :=
    Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmemj
  obtain ⟨i1, ct1, hAns1, hc1⟩ := ttpOK_later (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hA
  obtain ⟨i2, ct2, hAns2, hc2⟩ := ttpOK_later (Trace.erase.mono _ _ (Trace.prefix_le trP j)) hR
  -- the abort certificate comes from an `Abort1` step for `ct`
  have hab : ct1 = ct ∧ ActionAt trP.erase i1 (LAction.user (Action.Abort1 ct1)) := by
    rcases hc1 with ⟨a, b, hEq, hAb⟩ | ⟨a, b, p, s, hm, -⟩ | ⟨a, b, p, s, hm, -⟩
    · obtain ⟨xsk, hx⟩ := checkpcs_true (hres.2.1 _ _ _ hEq)
      obtain ⟨-, hl⟩ := node_inj hx
      simp only [List.cons.injEq] at hl
      obtain ⟨-, hl2⟩ := node_inj hl.1
      simp only [List.cons.injEq, and_true] at hl2
      exact ⟨hl2.2.symm, hAb⟩
    · rw [hpair] at hm; exact absurd (node_inj hm).1 (by decide)
    · rw [hpair] at hm; exact absurd (node_inj hm).1 (by decide)
  -- the resolve certificate comes from a `Resolve2` or `Resolve1` step for `ct`
  have hrs : ct2 = ct ∧ (ActionAt trP.erase i2 (LAction.user (Action.Resolve2 ct2)) ∨
      ActionAt trP.erase i2 (LAction.user (Action.Resolve1 ct2))) := by
    rcases hc2 with ⟨a, b, hEq, -⟩ | ⟨a, b, p, s, hm, hEq, hR2⟩ | ⟨a, b, p, s, hm, hEq, hR1⟩
    · obtain ⟨xsk, hx⟩ := checkpcs_true (hres.2.1 _ _ _ hEq)
      exact absurd (node_inj hx).1 (by decide)
    · obtain ⟨xsk, rfl⟩ := checkpcs_true (hres.2.1 _ _ _ hEq)
      rw [hpair, hpk, conv_eval] at hm
      obtain ⟨-, hl⟩ := node_inj hm
      simp only [List.cons.injEq] at hl
      obtain ⟨-, hl2⟩ := node_inj hl.1
      simp only [List.cons.injEq, and_true] at hl2
      exact ⟨hl2.2.symm, .inl hR2⟩
    · obtain ⟨xsk, rfl⟩ := checkpcs_true (hres.2.1 _ _ _ hEq)
      rw [hpair, hpk, conv_eval] at hm
      obtain ⟨-, hl⟩ := node_inj hm
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨-, hl2⟩ := node_inj hl.2
      simp only [List.cons.injEq, and_true] at hl2
      exact ⟨hl2.2.symm, .inr hR1⟩
  obtain ⟨rfl, hAb⟩ := hab
  obtain ⟨hct2, hRs⟩ := hrs
  subst hct2
  -- both steps answered `ct`: they are one step
  have hii : i1 = i2 := hres.1 _ i1 i2 ⟨hAns1, hAns2⟩
  subst hii
  exact abort_resolve_disjoint h hAb hRs

end Excl

end StatVerif_GM_Contract_Signing
